(* SBC7_12886.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12886) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12886_00 : ~halts (TM_from_str "1RB---_0LC0RG_0RE0LD_1LE1LB_0RF1LB_1LA1LF_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_0LE0RD_1RE1RB_0LF1RB_1RA1RF_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12886_01 : ~halts (TM_from_str "1RB---_0LC0RG_0RE1RD_1LE1RC_1RF0LD_0LD0RA_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12886_02 : ~halts (TM_from_str "1RB---_0LC0RG_0RE1RD_1LE1RC_1RF0LD_0LD0RA_0RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12886_03 : ~halts (TM_from_str "1RB---_0LC0RG_0RE1RD_1LE1RC_1RF0LD_1LC0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12886_04 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RC_1RE0LD_0LF0RA_1RA1LD_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12886_05 : ~halts (TM_from_str "1RB---_0LC0RG_1LF1RD_0RE0RA_1RF0LC_1RG1LE_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12886_06 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE0LG_1LB1RF_0RB1RA_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12886_07 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE1RB_1LB1RF_0RB0LG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12886_08 : ~halts (TM_from_str "1RB---_0LC0RG_1RE0RD_1LE0LB_0LF0RA_1LC0RA_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_12886_09 : ~halts (TM_from_str "1RB---_0LC1LB_0RE0LD_1RA1LB_1RF0RE_0RG0RE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12886_10 : ~halts (TM_from_str "1RB---_0LC1LC_0RD0LC_1LE1RG_0LF0RC_1RC1RA_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12886_11 : ~halts (TM_from_str "1RB---_0LC1LC_0RD0LD_1LE1RG_0LF0RC_1RC0RA_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12886_12 : ~halts (TM_from_str "1RB---_0LC1LC_0RF0LD_0LE1RC_1RC1LB_1LD0RG_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_0LF0RD_0RE1LC_1LC1RB_1RD0LG_0RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12886_13 : ~halts (TM_from_str "1RB---_0LC1LC_0RF1RD_1LE0RB_1RG1LC_0RG0LD_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12886_14 : ~halts (TM_from_str "1RB---_0LC1LC_0RG0LD_1RE0LE_0RF1RA_1LA1RC_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
