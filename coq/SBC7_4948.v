(* SBC7_4948.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4948) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_4948_00 : ~halts (TM_from_str "1RB0RB_0LC1RE_1RE1LD_1LB1LE_0RA1LF_---0LG_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LE_1LE1RD_1RB1RE_0LA1RF_---0RG_0RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4948_01 : ~halts (TM_from_str "1RB0RB_0LC1RF_---1LD_0LE1LD_1RA1RF_0RG0RA_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4948_02 : ~halts (TM_from_str "1RB0RB_0LC1RF_---1LD_0LE1LD_1RA1RF_0RG0RA_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_4948_03 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LC1LD_1LE0LG_1RA0LD_1RE---_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_0RC1RD_1RE0RG_1LA0RD_1LE---_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_4948_04 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LC1LD_1LE0LG_1RA0LD_1RE---_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_0RC1RD_1RE0RG_1LA0RD_1LE---_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4948_05 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LD1LC_1RE1RF_1RB---_0RG0RA_1RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4948_06 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LD1LC_1RE1RF_1RB---_0RG0RA_1RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_4948_07 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LG1LD_1LE0LG_1RA0LD_1RE---_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_0RG1RD_1RE0RG_1LA0RD_1LE---_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_4948_08 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LG1LD_1LE0LG_1RA0LD_1RE---_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_0RG1RD_1RE0RG_1LA0RD_1LE---_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4948_09 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA0RD_0LE---_1RD1LF_0LG0RG_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4948_10 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE0RB_1LB---_0RG0RE_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4948_11 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE0RB_1LB0LG_0RA0RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4948_12 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE0RB_1LB1LG_0RA0RE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4948_13 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE0RB_1LB1RC_0LE0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4948_14 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE0RB_1LB1RC_0RA0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
