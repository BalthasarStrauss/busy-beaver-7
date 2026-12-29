(* SBC7_5230.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5230) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5230_00 : ~halts (TM_from_str "1RB0RC_1LA1LG_---1LD_0RE0LF_1LF1RD_0LB1RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_---1RD_0LE0RF_1RF1LD_0RB1LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5230_01 : ~halts (TM_from_str "1RB0RC_1LA1LG_---1RD_0RE0LF_1LF0LA_0LB1RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_---1LD_0LE0RF_1RF0RA_0RB1LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5230_02 : ~halts (TM_from_str "1RB0RC_1LA1LG_---1RD_0RE0LF_1LF1RD_0LB1RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_---1LD_0LE0RF_1RF1LD_0RB1LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5230_03 : ~halts (TM_from_str "1RB0RC_1LA1LG_0LE1RD_1LE0RA_1LB0LF_0LE---_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0RE1LD_1RE0LA_1RB0RF_0RE---_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5230_04 : ~halts (TM_from_str "1RB0RC_1LA1LG_0LE1RD_1LE0RA_1LB0LF_0LE---_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0RE1LD_1RE0LA_1RB0RF_0RE---_0RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_5230_05 : ~halts (TM_from_str "1RB0RC_1LA1LG_0LE1RD_1LE0RA_1LB0LF_0LE---_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0RE1LD_1RE0LA_1RB0RF_0RE---_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5230_06 : ~halts (TM_from_str "1RB0RC_1LA1LG_0LE1RD_1LE0RA_1LB1LF_0LE---_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0RE1LD_1RE0LA_1RB1RF_0RE---_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5230_07 : ~halts (TM_from_str "1RB0RC_1LA1LG_0LE1RD_1LE0RA_1LB1LF_0LE---_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0RE1LD_1RE0LA_1RB1RF_0RE---_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5230_08 : ~halts (TM_from_str "1RB0RC_1LA1LG_0RD0RD_1LE1RA_0LF0LE_0LB---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0LD0LD_1RE1LA_0RF0RE_0RB---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5230_09 : ~halts (TM_from_str "1RB0RC_1LA1LG_1LC0RD_1LE1RA_1LF---_0LG0LE_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_1RC0LD_1RE1LA_1RF---_0RG0RE_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5230_10 : ~halts (TM_from_str "1RB0RC_1LA1LG_1LE1RD_1LE0RA_1LB1LF_0LE---_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_1RE1LD_1RE0LA_1RB1RF_0RE---_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5230_11 : ~halts (TM_from_str "1RB0RC_1LA1LG_1LF1LD_1RE---_0RC0LF_0LB0RD_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_1RF1RD_1LE---_0LC0RF_0RB0LD_0RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5230_12 : ~halts (TM_from_str "1RB0RC_1LA1RA_1RE0RD_0LC0RB_1LF0RG_1RD1LE_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5230_13 : ~halts (TM_from_str "1RB0RC_1LA1RB_0LA0RD_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5230_14 : ~halts (TM_from_str "1RB0RC_1LA1RB_0RD0RD_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
