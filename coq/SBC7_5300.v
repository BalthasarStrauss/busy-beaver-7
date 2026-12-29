(* SBC7_5300.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5300) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5300_00 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RE0LD_1LC1LB_1RB1RC_1RG0LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5300_01 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RE1LD_0LB1LG_---0RA_1RG0LD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LF_1LE1RD_0RB1RG_---0LA_1LG0RD_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=010111 d1a=- *)
Lemma sbc7_5300_02 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RE1LD_0LC0RA_0LE0LF_1RG1LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_5300_03 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RE1LD_1RA0LF_1RA0RE_1LC0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_5300_04 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RE1LD_1RA0LF_1RA0RE_1LC1LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_5300_05 : ~halts (TM_from_str "1RB0RC_1LC0RG_---1LD_0LE0RA_1LF0RA_1LA0LF_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_---1RD_0RE0LA_1RF0LA_1RA0RF_0RD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_5300_06 : ~halts (TM_from_str "1RB0RC_1LC0RG_---1LD_0LE0RA_1LF0RA_1LA0LF_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_---1RD_0RE0LA_1RF0LA_1RA0RF_1RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_5300_07 : ~halts (TM_from_str "1RB0RC_1LC0RG_---1LD_0LE0RA_1LF1RG_1LA0LF_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_---1RD_0RE0LA_1RF1LG_1RA0RF_0RD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5300_08 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LA0RD_---1LE_0LF1RF_1RG1LC_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5300_09 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LA1LD_1LE---_1RF0LB_0LF0RB_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_0RA1RD_1RE---_1LF0RB_0RF0LB_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5300_10 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LA1LD_1LE---_1RF0LB_0LF0RB_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_0RA1RD_1RE---_1LF0RB_0RF0LB_1LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5300_11 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LA1LD_1LE---_1RF0LB_0LG0RB_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_0RA1RD_1RE---_1LF0RB_0RG0LB_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5300_12 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LA1LD_1LE---_1RF0LB_0LG0RB_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_0RA1RD_1RE---_1LF0RB_0RG0LB_1LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5300_13 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LF1RD_---0RE_1LC1RA_1RG0LG_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5300_14 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LG1RD_1LF1RE_1LF---_1RA0LD_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
