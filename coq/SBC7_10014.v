(* SBC7_10014.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10014) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10014_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_1RB1RA_1LC1RG_---0LE_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_1LB1LA_1RC1LG_---0RE_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10014_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_1RD0RA_1RA0RG_0LC0RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10014_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_1RD0RA_1RA0RG_0LC0RD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10014_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_1RD0RA_1RA1RG_0LC0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10014_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_1RD0RA_1RA1RG_0LC0RD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_10014_05 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1LC_0LE1RA_1RA0RD_---0LG_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD1RC_0RE1LA_1LA0LD_---0RG_1RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10014_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1LD_1LA0RF_0LC1RB_0LB0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD1RD_1RA0LF_0RC1LB_0RB0LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10014_07 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_0LC0LG_0RA0LF_1RB0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC0RG_0LA0RF_1LB0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10014_08 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_0LC0LG_0RA0LF_1RB0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC0RG_0LA0RF_1LB0LC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10014_09 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_0LC0LG_0RA0LF_1RB0RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC0RG_0LA0RF_1LB0LE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10014_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_0LC0LG_0RA0LF_1RB1LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC0RG_0LA0RF_1LB1RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10014_11 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_0LC0LG_0RA0LF_1RB1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC0RG_0LA0RF_1LB1LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10014_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_0LC0RA_0RA0LA_0LG---_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC0LA_0LA0RA_0RG---_0LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10014_13 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_0LC0RA_0RA0LA_0LG---_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC0LA_0LA0RA_0RG---_0LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10014_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE0LD_0LC0RA_0RA0LF_1RB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE0RD_0RC0LA_0LA0RF_1LB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
