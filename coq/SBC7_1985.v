(* SBC7_1985.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1985) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_1985_00 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_1LE1LE_1RF0RA_1RG0RE_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_1RE1RE_1LF0LA_1LG0LE_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_1985_01 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_1LE1LE_1RF0RA_1RG0RE_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_1RE1RE_1LF0LA_1LG0LE_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_1985_02 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_1LE1LE_1RF0RA_1RG0RE_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_1RE1RE_1LF0LA_1LG0LE_1LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1985_03 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0LE_0LA1RE_1LF---_1RD1RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0RE_0RA1LE_1RF---_1LD1LG_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1985_04 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0LF_0RA1RE_0RD1LF_0RF0RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1985_05 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0LG_0LA1RE_0RF---_1RB0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0RG_0RA1LE_0LF---_1LB0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1985_06 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0LG_0LA1RE_0RF---_1RB0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0RG_0RA1LE_0LF---_1LB0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1985_07 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0LG_0LA1RE_0RF---_1RB0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0RG_0RA1LE_0LF---_1LB0LF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1985_08 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0LG_0LA1RE_0RF0LG_1RB1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0RG_0RA1LE_0LF0RG_1LB1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1985_09 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0LG_0LA1RE_0RF0RA_1RB1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0RG_0RA1LE_0LF0LA_1LB1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1985_10 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0LG_0LA1RE_0RF0RF_1RB1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0RG_0RA1LE_0LF0LF_1LB1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1985_11 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0LG_0LA1RE_1LD0RF_1RB0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0RG_0RA1LE_1RD0LF_1LB0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1985_12 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0LG_0LA1RE_1LD0RF_1RB0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0RG_0RA1LE_1RD0LF_1LB0LF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1985_13 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0LG_0LA1RE_1LE1RF_1RB0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0RG_0RA1LE_1RE1LF_1LB0LF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1985_14 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0LG_0RA1RE_0RD0LF_---1LA_0RG1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.
