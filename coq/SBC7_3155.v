(* SBC7_3155.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3155) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3155_00 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LG0RD_1RE---_1LF0RA_0LG0LC_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_3155_01 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LG0RD_1RE---_1LF0RA_1RB0LG_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3155_02 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RB1LA_0RE---_1RF0RC_1LG0LE_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LD_1LB1RA_0LE---_1LF0LC_1RG0RE_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_3155_03 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RB1LA_0RE0RA_1LF0RC_0LC1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LD_1LB1RA_0LE0LA_1RF0LC_0RC1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_3155_04 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RB1LA_0RE0RA_1LF0RC_0LC1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LD_1LB1RA_0LE0LA_1RF0LC_0RC1RG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;1;0;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_3155_05 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RB1LA_0RE0RC_1LF0RC_0LC1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LD_1LB1RA_0LE0LC_1RF0LC_0RC1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_3155_06 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RB1LA_0RE0RC_1LF0RC_0LC1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LD_1LB1RA_0LE0LC_1RF0LC_0RC1RG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;1;0;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3155_07 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RF0RD_1RE---_1LF0RA_0LG0LC_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3155_08 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RG1LA_0LC0RG_1LF0LB_1LB0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LD_1LG1RA_0RC0LG_1RF0RB_1RB0LD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3155_09 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RG1LA_0LC0RG_1LF0LD_1LD0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LD_1LG1RA_0RC0LG_1RF0RD_1RD0LD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3155_10 : ~halts (TM_from_str "1RB0LE_0LC1RE_0LA1RD_0LB0RG_0RF1LC_1LC1RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_3155_11 : ~halts (TM_from_str "1RB0LE_0LC1RE_0RE1RD_0RB1RG_1LF0LB_0LA0RD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3155_12 : ~halts (TM_from_str "1RB0LE_0LC1RE_0RG1RD_0LB---_0RF0LB_1LG1RC_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3155_13 : ~halts (TM_from_str "1RB0LE_0LC1RE_0RG1RD_0LB---_0RF0LE_1LG1RC_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3155_14 : ~halts (TM_from_str "1RB0LE_0LC1RE_0RG1RD_0LB---_0RF1RG_1LG1RC_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
