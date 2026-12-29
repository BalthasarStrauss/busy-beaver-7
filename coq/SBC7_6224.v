(* SBC7_6224.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6224) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6224_00 : ~halts (TM_from_str "1RB0RF_1LB0RC_0RD1LD_0LE1RA_1LC1LD_1RG1RC_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6224_01 : ~halts (TM_from_str "1RB0RF_1LB0RC_0RD1LD_0LE1RA_1LC1LD_1RG1RC_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6224_02 : ~halts (TM_from_str "1RB0RF_1LB0RC_1LA1LD_0LE---_0RF0LG_1LG1RE_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0LC_1RA1RD_0RE---_0LF0RG_1RG1LE_0RC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6224_03 : ~halts (TM_from_str "1RB0RF_1LB0RC_1LE0RD_1LA0LA_1LA1RF_---0LG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0LC_1RE0LD_1RA0RA_1RA1LF_---0RG_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6224_04 : ~halts (TM_from_str "1RB0RF_1LB0RC_1LE0RD_1LA0RD_1LA1RF_---0LG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0LC_1RE0LD_1RA0LD_1RA1LF_---0RG_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6224_05 : ~halts (TM_from_str "1RB0RF_1LB0RC_1LE0RD_1LA0RE_1LA1RF_---0LG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0LC_1RE0LD_1RA0LE_1RA1LF_---0RG_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_6224_06 : ~halts (TM_from_str "1RB0RF_1LB0RC_1LE1LD_1LE---_1RA0LG_1LG1RA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0LC_1RE1RD_1RE---_1LA0RG_1RG1LA_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6224_07 : ~halts (TM_from_str "1RB0RF_1LB0RC_1LE1RD_0RC1LB_1LA1RF_---0LG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0LC_1RE1LD_0LC1RB_1RA1LF_---0RG_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6224_08 : ~halts (TM_from_str "1RB0RF_1LB0RC_1LE1RD_0RE0RG_1LA0RF_0RC0LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6224_09 : ~halts (TM_from_str "1RB0RF_1LB0RC_1LE1RD_0RE1RG_1LA0RF_0RC0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6224_10 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD0LG_1LE0RC_0RF---_1LG1RA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_0RD0RG_1RE0LC_0LF---_1RG1LA_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6224_11 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD0LG_1LE0RD_0RF---_1LG1RA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_0RD0RG_1RE0LD_0LF---_1RG1LA_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6224_12 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD0LG_1LE0RD_0RF---_1LG1RA_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_0RD0RG_1RE0LD_0LF---_1RG1LA_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=110100 d1a=1 *)
Lemma sbc7_6224_13 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD0RD_1RE0LG_0RA1RE_---1RD_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_6224_14 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD1LG_1RE1LA_0RA1RC_---1RE_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_0RD1RG_1LE1RA_0LA1LC_---1LE_1RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.
