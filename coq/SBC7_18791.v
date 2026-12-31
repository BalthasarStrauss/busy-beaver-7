(* SBC7_18791.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18791) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18791_00 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1RD_0RF0RE_1RD0RC_1RG0LG_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18791_01 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1RD_1RF0RE_1RD0RC_1LF0LA_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18791_02 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LA0RD_---0LE_1RF0RC_0RB0RG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1111 d1=0111 d1a=- *)
Lemma sbc7_18791_03 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LE0LD_1LA0RA_1RF1LF_0RB1RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;1;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18791_04 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LE0RD_---1LC_1RF0LA_0RB0RG_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18791_05 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LE0RD_0RG1LC_1RF0LA_0RB0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18791_06 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RC0LD_1LA---_1RF0RE_1LA0RG_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18791_07 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RC0LD_1RE1LF_0RF---_0LA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LC0RD_1LE1RF_0LF---_0RA0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18791_08 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_1RE1LF_0RF0LD_0LA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_1LE1RF_0LF0RD_0RA0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_18791_09 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA1LD_1RB1RA_1LF0RF_1RA0RB_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [1] [1] [1;1;0] [1] [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18791_10 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD0LD_1RE1LF_0RF1RC_0LA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD0RD_1LE1RF_0LF1LC_0RA0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18791_11 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RE0LD_0RB1LF_0RF0LB_0LA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1LE0RD_0LB1RF_0LF0RB_0RA0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18791_12 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RE0LD_1RE1LF_0RF0LB_0LA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1LE0RD_1LE1RF_0LF0RB_0RA0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=8 qL=0 qR=1 d0=010111 d1=110111 d1a=11 *)
Lemma sbc7_18791_13 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_0LE1LB_1LA0LA_1RB1RG_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 8%nat E B F [0] [1] [1;1;0] [1] [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_18791_14 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LF0LD_0RE1RA_0LF---_1RG0LA_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.
