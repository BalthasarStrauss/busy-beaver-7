(* SBC7_13789.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13789) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_13789_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LG0LE_1LF0RA_1LA1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001100 d1a=- *)
Lemma sbc7_13789_01 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_1LC1LE_1LF0RA_1LG---_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [1] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;0] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_13789_02 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_1LG0LE_1LF0RA_1LA1RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13789_03 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RG_---1LE_1LF0RB_0RG0LB_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13789_04 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RG_---1LE_1LF1RG_0RG0LB_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13789_05 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1LE_0LG1LE_0RF0LF_1LC0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA1RE_0RG1RE_0LF0RF_1RC0LA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13789_06 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1LE_0LG1LE_1RF0LF_1LC0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA1RE_0RG1RE_1LF0RF_1RC0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13789_07 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1LE_1LG1LE_0RF0LF_1LC0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA1RE_1RG1RE_0LF0RF_1RC0LA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13789_08 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1LE_1LG1LE_1RF0LF_1LC0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA1RE_1RG1RE_1LF0RF_1RC0LA_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13789_09 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1LF_0LE0RD_1LF---_0RG0LG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA1RF_0RE0LD_1RF---_0LG0RG_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13789_10 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1LF_0LE1RD_---1LF_1RG0LG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA1RF_0RE1LD_---1RF_1LG0RG_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13789_11 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RE_0LF1LA_0RB1RG_0RA1LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13789_12 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RE_1LE1LA_0RB0RF_1RG0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13789_13 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RE_1LE1RD_0RB0RF_0RG0LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13789_14 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RE_1LE1RD_0RB0RF_1RG0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
