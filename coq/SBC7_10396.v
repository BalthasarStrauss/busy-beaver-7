(* SBC7_10396.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10396) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10396_00 : ~halts (TM_from_str "1RB1LG_1LC1LA_0RE0RD_0RC1RC_0RF0LF_1LB---_1RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10396_01 : ~halts (TM_from_str "1RB1LG_1LC1LA_1LB1LD_1RE0LF_1RC1RD_0LA0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RA_1RB1RD_1LE0RF_1LC1LD_0RA0LD_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10396_02 : ~halts (TM_from_str "1RB1LG_1LC1LB_1RD0LD_1LA1RE_1RG1RF_---0RG_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10396_03 : ~halts (TM_from_str "1RB1LG_1LC1LC_0LA1LD_1RE---_1LA0RF_1RG1RE_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RC_0RA1RD_1LE---_1RA0LF_1LG1LE_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10396_04 : ~halts (TM_from_str "1RB1LG_1LC1LC_0LA1RD_0RE0LC_0LF0RC_0RB---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RC_0RA1LD_0LE0RC_0RF0LC_0LB---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10396_05 : ~halts (TM_from_str "1RB1LG_1LC1LC_0LA1RD_0RE0LC_1LF0RC_0RB---_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RC_0RA1LD_0LE0RC_1RF0LC_0LB---_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10396_06 : ~halts (TM_from_str "1RB1LG_1LC1LC_0LA1RD_0RE0LC_1LF0RC_0RB---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RC_0RA1LD_0LE0RC_1RF0LC_0LB---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10396_07 : ~halts (TM_from_str "1RB1LG_1LC1LC_0RE0LD_1RC0LF_0LF1RE_1LA0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RC_0LE0RD_1LC0RF_0RF1LE_1RA0LD_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10396_08 : ~halts (TM_from_str "1RB1LG_1LC1LD_---1RD_1RF0LE_0LA0RD_1LA1RB_1RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_---1LD_1LF0RE_0RA0LD_1RA1LB_1LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10396_09 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LA0RD_1RF0LE_1RF---_0RB0LC_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_0RA0LD_1LF0RE_1LF---_0LB0RC_0RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10396_10 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LA0RD_1RF0LE_1RF---_0RB0LC_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_0RA0LD_1LF0RE_1LF---_0LB0RC_0RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10396_11 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LA1RD_---0RE_0LF1RB_0RB0LC_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_0RA1LD_---0LE_0RF1LB_0LB0RC_0RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10396_12 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LF0RD_1RE0LE_0RB0LC_1RE1LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_0RF0LD_1LE0RE_0LB0RC_1LE1RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10396_13 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LF0RD_1RE0LE_0RB0LC_1RE1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_0RF0LD_1LE0RE_0LB0RC_1LE1RA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10396_14 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LF0RD_1RE0LE_0RB0LC_1RE1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_0RF0LD_1LE0RE_0LB0RC_1LE1RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
