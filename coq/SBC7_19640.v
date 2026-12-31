(* SBC7_19640.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19640) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19640_00 : ~halts (TM_from_str "1RB1LD_1RC1RE_1RD1LC_0LC0RA_1LG0RF_0LD---_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_19640_01 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA1RF_1LB1LE_0LD0RC_0RE0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19640_02 : ~halts (TM_from_str "1RB1LD_1RC1RF_0RD0LF_1LE0RE_0LB1RC_0LA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_0LD0RF_1RE0LE_0RB1LC_0RA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19640_03 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RG_0RD0LE_1LC---_0RB0LG_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F G [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19640_04 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RG_0RD0LE_1LC---_0RB0LG_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F G [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19640_05 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RG_0RE1LD_0RA0LC_1RC---_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_19640_06 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RG_1RE0LE_1LC0LA_1LA1LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LG_1LE0RE_1RC0RA_1RA1RC_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D E [1] [1] [1;1;0] [1] [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19640_07 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1LD_0LG1LE_1RF---_1LG0RB_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1RD_0RG1RE_1LF---_1RG0LB_1RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_19640_08 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1RG_0LF0LE_1RF---_0RB1LC_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1LG_0RF0RE_1LF---_0LB1RC_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19640_09 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD1RF_0LE0LA_1RB0LC_1RG---_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F E [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19640_10 : ~halts (TM_from_str "1RB1LD_1RC1RF_1RD1LA_0LC1RE_0RB0LC_0RG0RE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19640_11 : ~halts (TM_from_str "1RB1LD_1RC1RF_1RD1LA_0LC1RE_0RB0LC_1RG0RE_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19640_12 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA---_0RE1LD_0RA0LF_1LA0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19640_13 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA---_1LE0LE_0LF0RB_1RD0LB_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA---_1RE0RE_0RF0LB_1LD0RB_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19640_14 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0RD_1RF0LE_0LB0LG_0LB0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B F [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
