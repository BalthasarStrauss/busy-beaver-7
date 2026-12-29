(* SBC7_4189.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4189) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_4189_00 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0RG_1LA1LE_0RF0LE_0LC0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0LG_1RA1RE_0LF0RE_0RC0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_4189_01 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0RG_1LF1LE_1RC1LC_1RA1RF_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_4189_02 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1LA_1LA1LE_0RC0LC_0LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1RA_1RA1RE_0LC0RC_0RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_4189_03 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1LA_1LA1LE_0RF0LC_0LG0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1RA_1RA1RE_0LF0RC_0RG0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_4189_04 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1LA_1LA1LE_0RF0LC_1LG0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1RA_1RA1RE_0LF0RC_1RG0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4189_05 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1LA_1LF1LE_---0LD_1RG0RA_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1RA_1RF1RE_---0RD_1LG0LA_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_4189_06 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1LA_1RE1LD_1LC0LB_0LG0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1RA_1LE1RD_1RC0RB_0RG0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_4189_07 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1LD_1RF1LE_0LA0LD_1RG1RA_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_4189_08 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1LE_1LA1LE_0RF0LC_0LG0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1RE_1RA1RE_0LF0RC_0RG0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_4189_09 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1LE_1LA1LE_0RF0LC_1LG0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1RE_1RA1RE_0LF0RC_1RG0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_4189_10 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1LE_1LA1LE_0RF0LC_1RG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1RE_1RA1RE_0LF0RC_1LG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4189_11 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1LG_1LA1LE_0RC1LD_0LE1RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1RG_1RA1RE_0LC1RD_0RE1LB_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_4189_12 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1LG_1LA1LE_0RF0LC_0LC0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1RG_1RA1RE_0LF0RC_0RC0LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_4189_13 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1LG_1LA1LE_0RF0LC_0LC0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1RG_1RA1RE_0LF0RC_0RC0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_4189_14 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1LG_1LA1LE_0RF0LE_0LC0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1RG_1RA1RE_0LF0RE_0RC0LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.
