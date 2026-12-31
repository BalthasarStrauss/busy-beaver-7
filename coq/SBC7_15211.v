(* SBC7_15211.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15211) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15211_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_1RC0LB_0LE0RA_0RD0RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15211_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RF1LD_0RD0LE_1LF---_0RG0LB_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15211_02 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RF1LD_0RD0LE_1LF---_0RG0RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15211_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RG1LD_0RD0LE_1LF---_0RG0LB_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15211_04 : ~halts (TM_from_str "1RB0RG_1LC1RG_---1LD_0RE0RA_1RB0LF_1LE1RF_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=100 d1a=- *)
Lemma sbc7_15211_05 : ~halts (TM_from_str "1RB0RG_1LC1RG_0LD1RC_---1LE_1LG1LF_0RA0LC_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_0RD1LC_---1RE_1RG1RF_0LA0RC_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C F [1] [0] [1] [0] [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15211_06 : ~halts (TM_from_str "1RB0RG_1LC1RG_0RF1LD_1LE0LC_1RF1LF_0LD0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_0LF1RD_1RE0RC_1LF1RF_0RD0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15211_07 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LE0LD_0RB---_1RF1LF_0LC0RA_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_1RE0RD_0LB---_1LF1RF_0RC0LA_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15211_08 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LE0LD_0RB---_1RF1LF_0LC0RA_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_1RE0RD_0LB---_1LF1RF_0RC0LA_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15211_09 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LE1LD_1LE---_1RF1LF_0LC0RA_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_1RE1RD_1RE---_1LF1RF_0RC0LA_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15211_10 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LE1LD_1LE0LC_1RF1LF_0LD0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_1RE1RD_1RE0RC_1LF1RF_0RD0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15211_11 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RD0LB_0LA1RE_1RF---_0RC0RA_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15211_12 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RD0LB_1LC1RE_1RF---_0RC0RA_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15211_13 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RD0LB_1RB1RE_1RF---_0RC0RA_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15211_14 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RD0LB_1RG1RE_1RF---_0RC0RA_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
