(* SBC7_3869.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3869) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3869_00 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LA1RD_0RG1RE_0LA---_0RG1RF_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3869_01 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LA1RG_1RC0LE_0LA0RD_1LD---_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RA1LG_1LC0RE_0RA0LD_1RD---_0RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3869_02 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD---_0LE1LD_1RE1RF_0LG0RG_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3869_03 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD0LD_1RE0LA_0RB1LA_1LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD0RD_1LE0RA_0LB1RA_1RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3869_04 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD0LD_1RE0LA_0RB1LA_1LE0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD0RD_1LE0RA_0LB1RA_1RE0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3869_05 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD0LG_1RE0LA_0RB1LA_1LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD0RG_1LE0RA_0LB1RA_1RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3869_06 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD0LG_1RE0LA_0RB1LA_1LE0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD0RG_1LE0RA_0LB1RA_1RE0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3869_07 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LA_0LE0RA_1RB1LC_1LG---_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RA_0RE0LA_1LB1RC_1RG---_0LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3869_08 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LA_0LE0RA_1RB1LC_1RF1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RA_0RE0LA_1LB1RC_1LF1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3869_09 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LA_0LE0RA_1RB1LC_1RG---_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RA_0RE0LA_1LB1RC_1LG---_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3869_10 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LA_0LE0RA_1RB1LC_1RG---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RA_0RE0LA_1LB1RC_1LG---_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3869_11 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LA_0LE0RA_1RF1LC_0LG---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RA_0RE0LA_1LF1RC_0RG---_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3869_12 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LE_0LE0RA_1RB1LC_0LG---_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RE_0RE0LA_1LB1RC_0RG---_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3869_13 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LE_0LE0RA_1RB1LC_1LG0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RE_0RE0LA_1LB1RC_1RG0RE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3869_14 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LE_1RE0LA_0RB1LA_1LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RE_1LE0RA_0LB1RA_1RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
