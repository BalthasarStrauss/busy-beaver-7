(* SBC7_16726.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16726) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16726_00 : ~halts (TM_from_str "1RB1RC_0RC0LE_0RD1RG_0LE1LE_1LF---_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16726_01 : ~halts (TM_from_str "1RB1RC_0RC0LE_0RD1RG_1LC1LE_1LF---_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16726_02 : ~halts (TM_from_str "1RB1RC_0RC0LE_0RD1RG_1LE0LC_1LF---_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16726_03 : ~halts (TM_from_str "1RB1RC_0RC0LE_0RD1RG_1LE1LE_1LF---_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16726_04 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0LF_0RA1LA_0RB0LA_0LG1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16726_05 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RD_0LA0RE_0LA0LF_1LG---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LD_0RA0LE_0RA0RF_1RG---_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16726_06 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RD_0LA0RE_0LA0LF_1LG---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LD_0RA0LE_0RA0RF_1RG---_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16726_07 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RD_0LA0RE_0LA0LF_1LG---_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LD_0RA0LE_0RA0RF_1RG---_0RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16726_08 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RD_0LA1RB_0LA1LF_0LB0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LD_0RA1LB_0RA1RF_0RB0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16726_09 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RD_0LA1RB_0LA1LF_0LB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LD_0RA1LB_0RA1RF_0RB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_16726_10 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RF_1LB1LG_1RF---_1RD0RG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LF_1RB1RG_1LF---_1LD0LG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16726_11 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD1LA_0LA0RB_1LD0RF_1RG---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16726_12 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD1LE_0LA0RB_0RF0RG_0LC1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16726_13 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD1LE_0LA1RC_0RG0RF_0RB0LC_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16726_14 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD1LF_0LA0RB_1LD0RF_0RG---_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
