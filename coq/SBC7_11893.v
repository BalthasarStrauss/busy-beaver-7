(* SBC7_11893.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11893) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11893_00 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1LB0LE_0RA1LG_1RF0LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1RB0RE_0LA1RG_1LF0RB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_11893_01 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1LB1LE_0RA0LG_---0LB_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1RB1RE_0LA0RG_---0RB_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_11893_02 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1LB1LE_0RA0LG_0LB0LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1RB1RE_0LA0RG_0RB0RB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_11893_03 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1LB1LE_0RA0LG_0RC0LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1RB1RE_0LA0RG_0LC0RB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_11893_04 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1LB1LE_0RA0LG_1RG0LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1RB1RE_0LA0RG_1LG0RB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11893_05 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1LB1LE_0RA1LG_0RA0LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1RB1RE_0LA1RG_0LA0RB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_11893_06 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1LB1RF_0RA0LG_---0LB_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1RB1LF_0LA0RG_---0RB_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_11893_07 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1LB1RF_0RA0LG_1RG0LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1RB1LF_0LA0RG_1LG0RB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11893_08 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RG1LD_1LE0LC_1RA1LE_0RE0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_11893_09 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RG1LD_1LE0LC_1RA1RE_0RE0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_11893_10 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RG1LD_1LE0LC_1RA1RE_0RE1LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_11893_11 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RG1LD_1LE0LC_1RA1RE_0RE1RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_11893_12 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RG1LD_1LE0LC_1RA1RE_0RE1RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11893_13 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RG1LD_1RE0LC_1RA1LE_0RE0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11893_14 : ~halts (TM_from_str "1RB1RF_0LC0RD_---1LD_0LE0RG_1LA0LB_1LB1RG_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LD_---1RD_0RE0LG_1RA0RB_1RB1LG_0LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
