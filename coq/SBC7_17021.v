(* SBC7_17021.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17021) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17021_00 : ~halts (TM_from_str "1RB1RE_0RC0RF_0LD1LF_0LA---_1LA0LC_1LG0RG_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LF_0RD1RF_0RA---_1RA0RC_1RG0LG_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17021_01 : ~halts (TM_from_str "1RB1RE_0RC0RF_0LD1LF_1LA0RE_---0LC_1LD0RG_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LF_0RD1RF_1RA0LE_---0RC_1RD0LG_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17021_02 : ~halts (TM_from_str "1RB1RE_0RC0RF_0RD0LF_1LD1RE_---1LC_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LF_0LD0RF_1RD1LE_---1RC_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10110 d1=01110 d1a=01 *)
Lemma sbc7_17021_03 : ~halts (TM_from_str "1RB1RE_0RC0RF_0RD0RG_0RE1LA_1LD0LE_1RA0RF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [0;0;0;1] [0] [1;0;1;1;0] [0;1;1;1;0] [0;0;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10110 d1=01110 d1a=01 *)
Lemma sbc7_17021_04 : ~halts (TM_from_str "1RB1RE_0RC0RF_0RD0RG_0RE1LA_1LD0LE_1RA0RF_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [0;0;1;0] [0] [1;0;1;1;0] [0;1;1;1;0] [0;0;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=10111 d1a=101 *)
Lemma sbc7_17021_05 : ~halts (TM_from_str "1RB1RE_0RC0RF_0RD0RG_0RE1LA_1LD0LE_1RA1RF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [0;0;1;0] [1] [0;1;0;1;1] [1;0;1;1;1] [0;0;1;0;0] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=10111 d1a=101 *)
Lemma sbc7_17021_06 : ~halts (TM_from_str "1RB1RE_0RC0RF_0RD0RG_0RE1LA_1LD0LE_1RA1RF_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [0;1;0;0] [1] [0;1;0;1;1] [1;0;1;1;1] [0;0;1;0;0] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10110 d1=01110 d1a=01 *)
Lemma sbc7_17021_07 : ~halts (TM_from_str "1RB1RE_0RC0RF_0RD1RG_0RE1LA_1LD0LE_1RA0RF_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [0;0;0;1] [0] [1;0;1;1;0] [0;1;1;1;0] [0;0;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=10111 d1a=101 *)
Lemma sbc7_17021_08 : ~halts (TM_from_str "1RB1RE_0RC0RF_0RD1RG_0RE1LA_1LD0LE_1RA1RF_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [0;1;0;0] [1] [0;1;0;1;1] [1;0;1;1;1] [0;0;1;0;0] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17021_09 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD---_1LA0RE_0RF0LE_0LB1RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17021_10 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD0RG_0LE0LA_0RF0LC_1RA0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17021_11 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD0RG_0LE0RB_0RF0LC_1RA0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17021_12 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD0RG_0LE0RB_0RF0LC_1RA0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17021_13 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD0RG_0LE0RF_0RF0LC_1RA0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17021_14 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RA_0LA0RE_0LF0RG_0LC0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
