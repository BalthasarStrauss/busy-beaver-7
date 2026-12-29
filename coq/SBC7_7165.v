(* SBC7_7165.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7165) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_7165_00 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD1LG_0RA0LE_1LC0RA_1LE0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD1RG_0LA0RE_1RC0LA_1RE0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_7165_01 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD1LG_1RB0LE_1LC0RA_1LE0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD1RG_1LB0RE_1RC0LA_1RE0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_7165_02 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD1LG_1RB0LE_1LC0RD_1LE0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD1RG_1LB0RE_1RC0LD_1RE0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7165_03 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RB_0RE0LA_1LF---_0LA0RG_0LE1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7165_04 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RB_0RE1LF_0LF---_0LA1RG_0LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7165_05 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RB_0RE1LF_1LF---_0LA1RG_0LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7165_06 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RB_1RE1LF_0LD---_0LA1RG_0LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7165_07 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RB_1RE1LF_0LF---_0LA1RG_0LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7165_08 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RB_1RE1LF_1LB---_0LA1RG_0LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_7165_09 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RB_1RE1LF_1LD---_0LA1RG_0LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_7165_10 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD0LD_0LF0RE_1LC---_1LG0RG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_0RD0RD_0RF0LE_1RC---_1RG0LG_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_7165_11 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD0LD_0LF1RE_1LC---_1LG0RD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_0RD0RD_0RF1LE_1RC---_1RG0LD_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_7165_12 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD0LD_0LF1RE_1LC---_1LG0RG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_0RD0RD_0RF1LE_1RC---_1RG0LG_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_7165_13 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD0LD_0LF1RE_1LC---_1LG1LA_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_0RD0RD_0RF1LE_1RC---_1RG1RA_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7165_14 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD0RB_1RE0LE_0RF1LA_0LG---_1LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.
