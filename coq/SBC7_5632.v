(* SBC7_5632.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5632) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5632_00 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LG1RA_0RE---_0RF1LG_0LC1RA_1RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5632_01 : ~halts (TM_from_str "1RB0RD_1LC0RF_0RE1LD_0LB1LG_---0LF_1RG0LD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_0LE1RD_0RB1RG_---0RF_1LG0RD_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5632_02 : ~halts (TM_from_str "1RB0RD_1LC0RF_0RG1RA_0LE0LG_0RF0LG_1RC---_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5632_03 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA0RD_0RF0LE_1LC---_1LC1RG_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_5632_04 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1RA_0LE1LD_0LB0RA_1LE0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1LA_0RE1RD_0RB0LA_1RE0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_5632_05 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1RA_0LE1LD_0LB0RG_1LE0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1LA_0RE1RD_0RB0LG_1RE0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5632_06 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1RA_1RE0RE_1LB0LG_---0RG_0LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5632_07 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1RD_---0LE_1LB0LC_1LC0RG_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1LD_---0RE_1RB0RC_1RC0LG_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5632_08 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1RD_---0LE_1LB0LC_1LC1RG_0RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1LD_---0RE_1RB0RC_1RC1LG_0LF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5632_09 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1RD_---0LE_1LB0LC_1LC1RG_0RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1LD_---0RE_1RB0RC_1RC1LG_0LF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5632_10 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1RD_---0LE_1LB0LC_1LG0RG_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1LD_---0RE_1RB0RC_1RG0LG_1RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5632_11 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1RD_---0LE_1LF0LC_1LC0RG_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1LD_---0RE_1RF0RC_1RC0LG_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5632_12 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1RD_---0LE_1LF0LC_1LC1RG_0RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1LD_---0RE_1RF0RC_1RC1LG_0LF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5632_13 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD0LC_0RE0LF_---1LA_1LC1RG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RD0RC_0LE0RF_---1RA_1RC1LG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5632_14 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD0LC_1LE---_0LF0LG_1RE0RA_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1RD0RC_1RE---_0RF0RG_1LE0LA_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.
