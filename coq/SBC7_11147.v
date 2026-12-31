(* SBC7_11147.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11147) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11147_00 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RF0RD_0RB0LE_1LF1LA_1RB0LA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_11147_01 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LD0RA_0LF0LE_0RD---_1LG1LF_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1RD0LA_0RF0RE_0LD---_1RG1RF_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_11147_02 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LD1RA_1LE1RD_0LA0LF_1RG1LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E C B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_11147_03 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LE0RD_1RG0LC_0RA0LF_0LB---_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_11147_04 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LE1RD_1LB0LA_0RA0LF_0LB---_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_11147_05 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LE1RD_1LB1LE_0RA0LF_0LB---_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_11147_06 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LG0LD_1LE1LA_1LF---_0LC0RC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1RG0RD_1RE1RA_1RF---_0RC0LC_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11147_07 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_0LE0LF_0RB---_0LB1LC_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=111 *)
Lemma sbc7_11147_08 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_0LE1LB_0LF---_0RB1RF_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11147_09 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_0LE1LB_0RE1LF_0LB---_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11147_10 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_0LE1LB_0RF---_1LC---_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11147_11 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_0LE1LB_0RF---_1LC---_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11147_12 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_0LE1LB_0RF---_1LC0LB_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11147_13 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_0LE1LB_0RF---_1LC0LF_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11147_14 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_0LE1LB_0RF---_1LC0RC_1LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
