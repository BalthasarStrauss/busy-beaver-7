(* SBC7_10145.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10145) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_10145_00 : ~halts (TM_from_str "1RB1LG_0LC0RD_0RE1RD_0RE---_1LF1RA_0LA0LB_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_10145_01 : ~halts (TM_from_str "1RB1LG_0LC0RD_0RF1RD_0RE---_0LC1RA_1LG0LB_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_10145_02 : ~halts (TM_from_str "1RB1LG_0LC0RD_0RF1RD_0RE---_0LC1RA_1LG0LE_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_10145_03 : ~halts (TM_from_str "1RB1LG_0LC0RD_0RF1RD_1RE0RG_1LF0RA_---0LA_1LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_10145_04 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA0LC_1RE---_0RF1LG_1RB0LG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1RA0RC_1LE---_0LF1RG_1LB0RG_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10145_05 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA0LC_1RE---_1LF0RF_0RB0LC_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10145_06 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA0LC_1RE---_1RF0RG_1LC1RG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1RA0RC_1LE---_1LF0LG_1RC1LG_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10145_07 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA0LC_1RE---_1RF1RB_1LC1RG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1RA0RC_1LE---_1LF1LB_1RC1LG_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10145_08 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA0LC_1RE---_1RF1RF_1LC1RG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1RA0RC_1LE---_1LF1LF_1RC1LG_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10145_09 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA0RD_1RE---_1LF0RF_0RB0LF_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10145_10 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1LA_1RE---_1LF0RF_0RB0LA_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10145_11 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1LA_1RE---_1LF0RF_0RB0LC_1RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10145_12 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1LD_1RC1RE_---0RF_0RB0LF_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10145_13 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1LD_1RE---_1LF0RF_0RB0LF_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10145_14 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LD0LB_0RE0LE_0RF1LA_1LG1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1RD0RB_0LE0RE_0LF1RA_1RG1RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
