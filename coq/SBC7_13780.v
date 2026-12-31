(* SBC7_13780.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13780) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13780_00 : ~halts (TM_from_str "1RB0LD_1RC1LA_0LB---_0RE0LC_1LF0RF_0LG1LD_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_0RB---_0LE0RC_1RF0LF_0RG1RD_1LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13780_01 : ~halts (TM_from_str "1RB0LD_1RC1LA_0LB---_0RE0LC_1LF0RF_0LG1LD_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_0RB---_0LE0RC_1RF0LF_0RG1RD_1LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13780_02 : ~halts (TM_from_str "1RB0LD_1RC1LA_0LB---_1RE0RF_1LD1RG_0LB1LE_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13780_03 : ~halts (TM_from_str "1RB0LD_1RC1LA_0LB1LF_1RE0RC_1LD1RG_1LD---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13780_04 : ~halts (TM_from_str "1RB0LD_1RC1LA_0RD1LD_0RE0RE_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_0LD1RD_0LE0LE_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13780_05 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LA0LF_0RE0LB_0LA0RF_1RC0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13780_06 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LA0LF_0RE0LB_0LA0RG_1RD0RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13780_07 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LA0RF_0RE0LB_1LB0RG_1RA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13780_08 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LA1RD_1RE0LE_0RC0LF_0RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13780_09 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LA1RF_1RE0LB_0RC---_0RG1RG_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13780_10 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LB0RF_0RE1RG_0LC---_1RD0RF_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13780_11 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LD0RB_0LF1LE_0RF0LC_0LG1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_1RD0LB_0RF1RE_0LF0RC_0RG1LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13780_12 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LD0RB_0LF1LE_0RF0LC_1LG1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_1RD0LB_0RF1RE_0LF0RC_1RG1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13780_13 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LD0RB_0LF1LE_0RF0LC_1LG1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_1RD0LB_0RF1RE_0LF0RC_1RG1LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13780_14 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LD0RE_1RF1LC_0RG0LC_---1RA_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.
