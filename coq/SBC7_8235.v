(* SBC7_8235.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8235) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8235_00 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LD_0LE0RG_0LF0RA_1LA0LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RD_0RE0LG_0RF0LA_1RA0RE_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8235_01 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LD_0LE1RG_0LF0RA_1LA0LE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RD_0RE1LG_0RF0LA_1RA0RE_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8235_02 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LD_0LE1RG_0LF0RA_1LA0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RD_0RE1LG_0RF0LA_1RA0RE_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_8235_03 : ~halts (TM_from_str "1RB1LD_1LB1LC_0RD---_1LF0RE_0RF0LD_1RG0LA_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_8235_04 : ~halts (TM_from_str "1RB1LD_1LB1LC_1RA0RG_---0LE_0LF0LB_1LA1LC_0RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1LA0LG_---0RE_0RF0RB_1RA1RC_0LB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8235_05 : ~halts (TM_from_str "1RB1LD_1LB1RC_---0RD_0LE1LE_0RF0LG_1LG1RE_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_---0LD_0RE1RE_0LF0RG_1RG1LE_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8235_06 : ~halts (TM_from_str "1RB1LD_1LB1RC_---0RD_1LE1RF_0LA0RF_1LB0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_---0LD_1RE1LF_0RA0LF_1RB0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8235_07 : ~halts (TM_from_str "1RB1LD_1LB1RC_0LE0RD_1LE0RF_0LA0RG_0LA0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_0RE0LD_1RE0LF_0RA0LG_0RA0LE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8235_08 : ~halts (TM_from_str "1RB1LD_1LB1RC_0LE0RD_1LE0RF_0LA0RG_0LA0RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_0RE0LD_1RE0LF_0RA0LG_0RA0LF_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8235_09 : ~halts (TM_from_str "1RB1LD_1LB1RC_0LE0RD_1LE1RF_0LA0RG_1LB1LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_0RE0LD_1RE1LF_0RA0LG_1RB1RC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8235_10 : ~halts (TM_from_str "1RB1LD_1LB1RC_0LF0RD_1LE1RB_0LA0RF_---0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_0RF0LD_1RE1LB_0RA0LF_---0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8235_11 : ~halts (TM_from_str "1RB1LD_1LB1RC_0LF0RD_1LE1RB_0LA0RG_0LE1LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_0RF0LD_1RE1LB_0RA0LG_0RE1RC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8235_12 : ~halts (TM_from_str "1RB1LD_1LB1RC_0LF0RD_1LE1RB_0LA0RG_0LE1LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_0RF0LD_1RE1LB_0RA0LG_0RE1RC_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8235_13 : ~halts (TM_from_str "1RB1LD_1LB1RC_0LF0RD_1LE1RB_0LA0RG_0LE1LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_0RF0LD_1RE1LB_0RA0LG_0RE1RC_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8235_14 : ~halts (TM_from_str "1RB1LD_1LB1RC_0RB0RD_0LE1LF_1RC0LF_0LA0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_0LB0LD_0RE1RF_1LC0RF_0RA0RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
