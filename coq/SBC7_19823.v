(* SBC7_19823.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19823) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19823_00 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_1RF0LA_0RE0LC_1RC0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19823_01 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_1RF0LA_0RE0LC_1RC1LG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19823_02 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_1RF0LA_0RE0LC_1RC1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19823_03 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_1RF0LA_0RE0LC_1RC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19823_04 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_1RF0LA_0RE0LF_1LD0LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19823_05 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RG_1RB0LA_0RE0LC_1RC---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19823_06 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LE_1LC0RA_0LG1RA_1LD0LF_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C D [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19823_07 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD---_0LG0RE_1RF0LD_1LB1RB_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_0RD---_0RG0LE_1LF0RD_1RB1LB_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G D [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19823_08 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD---_0LG0RE_1RF0LD_1LG1RB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_0RD---_0RG0LE_1LF0RD_1RG1LB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [1] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_19823_09 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD1LG_1LF1LA_1RF---_1RB0LC_0RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_0RD1RG_1RF1RA_1LF---_1LB0RC_0LF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19823_10 : ~halts (TM_from_str "1RB1LE_1RC0RG_0RD1LB_1LE1RA_0LF1RE_1RC0LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19823_11 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD---_0RE0RA_1RA0LF_1LA1RD_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_19823_12 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD---_1LA0RA_0LF1RG_1LA1LF_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD---_1RA0LA_0RF1LG_1RA1RF_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [0;1] [1] [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19823_13 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0LF_1LG1LE_0LC0LA_0RC1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0RF_1RG1RE_0RC0RA_0LC1LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19823_14 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0RA_0LE0LA_0RF0LC_1RB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
