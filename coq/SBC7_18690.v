(* SBC7_18690.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18690) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18690_00 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD0RA_1RE1LG_1LF0LF_1RC0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18690_01 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD0RA_1RE1LG_1LF0LF_1RC0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18690_02 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LG_1RE0LF_1LA0LC_1LE0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD1RG_1LE0RF_1RA0RC_1RE0LB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18690_03 : ~halts (TM_from_str "1RB0LF_0RC0RB_0RD---_1LE1RF_0LF1RA_1RG1LE_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18690_04 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_1RE---_1LG0LF_0LD1RE_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18690_05 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1RA_0LE0LG_1RD0LF_1RC0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18690_06 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1RA_0LE1RC_1RD0LF_1LG0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18690_07 : ~halts (TM_from_str "1RB0LF_0RC0RC_0LD0RE_1RE0LG_1LA1RB_1RB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LC_0RD0LE_1LE0RG_1RA1LB_1LB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_18690_08 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD0LE_1RE1RC_1LA0LG_1LB0RE_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18690_09 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD1LG_1LE1RF_0LF1RA_1RC1LE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18690_10 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LB1RD_1RE0RG_1LA1RC_1LA0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18690_11 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LB1RD_1RE0RG_1LA1RC_1LA0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18690_12 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LB1RD_1RE0RG_1LF1RC_1LA0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18690_13 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LE_1RE0RG_1LA0RC_1LA1LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18690_14 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LE_1RE0RG_1LA0RC_1LA1LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
