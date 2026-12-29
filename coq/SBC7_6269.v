(* SBC7_6269.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6269) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6269_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_0RB1LF_0RD0LB_1RB1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE0RD_0LB1RF_0LD0RB_1LB1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_6269_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_0RE1LD_0RF1LG_1RC1RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_6269_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_0RE1LG_0RF1LG_1RC1RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_6269_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_1LC0RB_1RF1LB_0LA1RG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_6269_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_1LC0RB_1RF1LD_0LA1RG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_6269_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_1LC0RD_1RF1LB_0LA1RG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_6269_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_1LC0RD_1RF1LD_0LA1RG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6269_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_1LE0RF_1LA0LG_0LE---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE0RD_1RE0LF_1RA0RG_0RE---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6269_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_1LE1LA_1LA0LG_0LE---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE0RD_1RE1RA_1RA0RG_0RE---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6269_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_1LC---_1RB0LG_0RA0LF_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE1RD_1RC---_1LB0RG_0LA0RF_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6269_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_1LC---_1RB0LG_0RA0LF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE1RD_1RC---_1LB0RG_0LA0RF_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6269_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_1LC---_1RB0LG_0RA0LF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE1RD_1RC---_1LB0RG_0LA0RF_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6269_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_1LC---_1RB0LG_0RA0LF_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE1RD_1RC---_1LB0RG_0LA0RF_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6269_13 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_1LC---_1RB0LG_0RA1RB_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE1RD_1RC---_1LB0RG_0LA1LB_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6269_14 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_1LC---_1RB0LG_0RA1RB_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE1RD_1RC---_1LB0RG_0LA1LB_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
