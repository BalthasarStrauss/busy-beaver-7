(* SBC7_5618.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5618) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5618_00 : ~halts (TM_from_str "1RB0RD_1LC0RB_0RA1LC_1RE0LD_1RF---_1RB0LG_1LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5618_01 : ~halts (TM_from_str "1RB0RD_1LC0RB_0RE0LD_1LA1LF_1LD1RB_0LG---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LB_0LE0RD_1RA1RF_1RD1LB_0RG---_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5618_02 : ~halts (TM_from_str "1RB0RD_1LC0RB_0RE0LD_1LA1LF_1LD1RB_0LG---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LB_0LE0RD_1RA1RF_1RD1LB_0RG---_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5618_03 : ~halts (TM_from_str "1RB0RD_1LC0RB_0RE0LD_1LA1LF_1LD1RB_0LG---_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LB_0LE0RD_1RA1RF_1RD1LB_0RG---_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5618_04 : ~halts (TM_from_str "1RB0RD_1LC0RB_0RE0LD_1LA1LF_1RF1RB_0LG---_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LB_0LE0RD_1RA1RF_1LF1LB_0RG---_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5618_05 : ~halts (TM_from_str "1RB0RD_1LC0RB_0RG0LD_0LE---_1LF1LA_0LC0LE_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LB_0LG0RD_0RE---_1RF1RA_0RC0RE_0LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5618_06 : ~halts (TM_from_str "1RB0RD_1LC0RB_0RG0LD_0LE---_1LF1LA_0LC0LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LB_0LG0RD_0RE---_1RF1RA_0RC0RE_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5618_07 : ~halts (TM_from_str "1RB0RD_1LC0RB_0RG0LD_0LE---_1LF1LG_0LC0LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LB_0LG0RD_0RE---_1RF1RG_0RC0RE_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5618_08 : ~halts (TM_from_str "1RB0RD_1LC0RB_1LE0LD_1RA0LF_0LC0LC_1LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LB_1RE0RD_1LA0RF_0RC0RC_1RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5618_09 : ~halts (TM_from_str "1RB0RD_1LC0RB_1LE0LD_1RA0LF_0LC0LC_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LB_1RE0RD_1LA0RF_0RC0RC_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5618_10 : ~halts (TM_from_str "1RB0RD_1LC0RB_1LE0LD_1RA0LF_0LC0LC_1LD1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LB_1RE0RD_1LA0RF_0RC0RC_1RD1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5618_11 : ~halts (TM_from_str "1RB0RD_1LC0RB_1LE0LD_1RA0LF_0LC1LC_1LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LB_1RE0RD_1LA0RF_0RC1RC_1RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5618_12 : ~halts (TM_from_str "1RB0RD_1LC0RB_1LE0LD_1RA0LF_0LC1LC_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LB_1RE0RD_1LA0RF_0RC1RC_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5618_13 : ~halts (TM_from_str "1RB0RD_1LC0RB_1LE0LD_1RA0LF_0LC1LC_1LD1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LB_1RE0RD_1LA0RF_0RC1RC_1RD1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5618_14 : ~halts (TM_from_str "1RB0RD_1LC0RB_1RA0LB_1RE1LG_0RC0RF_1RD---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
