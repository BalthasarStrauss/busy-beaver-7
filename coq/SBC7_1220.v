(* SBC7_1220.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1220) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1220_00 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF0LD_1LA0RC_---1LC_1LG0RF_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LF0RD_1RA0LC_---1RC_1RG0LF_1LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1220_01 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF0LD_1LA0RG_---1LC_1LC0RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LF0RD_1RA0LG_---1RC_1RC0LG_1LF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1220_02 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF0LD_1LA0RG_---1LC_1LC0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LF0RD_1RA0LG_---1RC_1RC0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1220_03 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF0LD_1LA1LF_---0RD_1LC0RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LF0RD_1RA1RF_---0LD_1RC0LG_1LF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1220_04 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF0LD_1LA1LF_---0RD_1LC0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LF0RD_1RA1RF_---0LD_1RC0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1220_05 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF0LD_1LA1LF_---1LC_1LC0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LF0RD_1RA1RF_---1RC_1RC0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_1220_06 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF0LD_1LE0RG_1LB0RD_0RD---_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LF0RD_1RE0LG_1RB0LD_0LD---_1LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_1220_07 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF0LD_1LE1LF_1LB0RG_0RE---_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LF0RD_1RE1RF_1RB0LG_0LE---_0LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1220_08 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF1LD_1LA1LF_0LC0RB_0RG---_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LF1RD_1RA1RF_0RC0LB_0LG---_1RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1220_09 : ~halts (TM_from_str "1RB0LB_0LC1LF_---1LD_0LE0LA_1LF0RG_1LA1RE_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RF_---1RD_0RE0RA_1RF0LG_1RA1LE_1LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_1220_10 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RD1RC_1LE0RA_1RB0LG_0LB0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RF_0LD1LC_1RE0LA_1LB0RG_0RB0RE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_1220_11 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RD1RC_1LE0RA_1RB1LG_0LB0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RF_0LD1LC_1RE0LA_1LB1RG_0RB0RE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_1220_12 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RE1RD_1RC0RG_1LF1RA_0LA1LC_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_1220_13 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RE1RD_1RC0RG_1LF1RA_0LA1LC_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1220_14 : ~halts (TM_from_str "1RB0LB_0LC1LF_1LF1LD_1LE---_0RA1LB_1RF0RG_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RF_1RF1RD_1RE---_0LA1RB_1LF0LG_0LD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
