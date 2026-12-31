(* SBC7_13660.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13660) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_13660_00 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD1LF_1LE0LG_1LF0LE_0LB1LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1LD1RF_1RE0RG_1RF0RE_0RB1RA_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13660_01 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD1RA_1LE1RD_1RC0LD_1RG0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13660_02 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD1RE_1LC1RA_0RA1LE_1RD0RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13660_03 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD1RG_0RE1LB_1LF1RC_0LC0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13660_04 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LC1RD_0RE0RB_1LF1RA_0LA0LD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13660_05 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LC1RD_0RE0RB_1LF1RA_0LA1LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13660_06 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD---_0RE0LB_1RF0RC_1LG1RD_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13660_07 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD0LF_1RE0LE_0RF0LE_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13660_08 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD0LF_1RE0LE_0RF1RC_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13660_09 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD0RA_1LE0RB_0LG0LF_1LA---_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_0RD0LA_1RE0LB_0RG0RF_1RA---_1RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13660_10 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD0RE_1RE0LE_0RF0LE_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13660_11 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD0RE_1RE0LE_0RF0LE_1LC1RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13660_12 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD0RE_1RE0LE_0RF1RC_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13660_13 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD0RE_1RE0LE_0RF1RC_1LC1RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13660_14 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD0RE_1RE1LC_0RF0LF_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.
