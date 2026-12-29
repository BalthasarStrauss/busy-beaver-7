(* SBC7_7791.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7791) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7791_00 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0RA_0LE0RA_1LA0LD_1RC1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RD0LA_0RE0LA_1RA0RD_1LC1LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7791_01 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0RA_0LE0RA_1LA0LG_1RC1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RD0LA_0RE0LA_1RA0RG_1LC1RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7791_02 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0RA_0LE0RA_1LA0LG_1RC1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RD0LA_0RE0LA_1RA0RG_1LC1RC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7791_03 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0RA_1LE0LG_1RC0LD_0RC0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7791_04 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0RA_1LE0LG_1RC0RA_0RC0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7791_05 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0RA_1LE0LG_1RE0RA_0RC0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_7791_06 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LE0LD_0RC---_1LA1RG_1RE1RE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_7791_07 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LE0LD_0RC0RA_1LA1RD_1RE0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_7791_08 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LE0LD_0RC0RA_1LA1RD_1RE0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_7791_09 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LE0LD_0RC0RA_1LA1RD_1RE1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_7791_10 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LE0LD_0RC0RG_1LA1RD_1RE0RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0010 d1a=1 *)
Lemma sbc7_7791_11 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LE0LD_1LE0LD_1RB0RA_1RG---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RE0RD_1RE0RD_1LB0LA_1LG---_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7791_12 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LF0LD_1LE0RA_1LA0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RF0RD_1RE0LA_1RA0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7791_13 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LF0LD_1LE0RF_1LA0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RF0RD_1RE0LF_1RA0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7791_14 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RE1LD_1RE0LG_1RB0LF_0LC1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0LE1RD_1LE0RG_1LB0RF_0RC1RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
