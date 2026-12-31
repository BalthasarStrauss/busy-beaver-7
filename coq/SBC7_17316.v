(* SBC7_17316.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17316) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_17316_00 : ~halts (TM_from_str "1RB1RG_1LC1LA_1LA0LD_0LE1LG_1LF---_1RG0LB_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_17316_01 : ~halts (TM_from_str "1RB1RG_1LC1LA_1RB0RD_1RA0LE_1LF1RF_1LD0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17316_02 : ~halts (TM_from_str "1RB1RG_1LC1LA_1RF1LD_0RE0RB_0RF0LB_1LD0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17316_03 : ~halts (TM_from_str "1RB1RG_1LC1LA_1RF1LD_0RE0RB_0RF0LE_0LB0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17316_04 : ~halts (TM_from_str "1RB1RG_1LC1LA_1RF1LD_0RE1RB_0RF0LB_1LD0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17316_05 : ~halts (TM_from_str "1RB1RG_1LC1LA_1RF1LD_0RE1RB_0RF0LE_0LB0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17316_06 : ~halts (TM_from_str "1RB1RG_1LC1LA_1RF1LD_0RE1RG_0RF0LB_0LB0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17316_07 : ~halts (TM_from_str "1RB1RG_1LC1LA_1RF1LD_0RE1RG_0RF0LB_1LD0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17316_08 : ~halts (TM_from_str "1RB1RG_1LC1LA_1RF1LD_0RE1RG_0RF0LE_0LB0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_17316_09 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LA1LD_1LE1RF_0RF0LB_---1LG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_0RA1RD_1RE1LF_0LF0RB_---1RG_1LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_17316_10 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD0RB_1LC1LE_1LF---_1RG0LD_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_0LD0LB_1RC1RE_1RF---_1LG0RD_1RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_17316_11 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LE0LD_0RC---_1LF0LD_1RG0LC_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RE0RD_0LC---_1RF0RD_1LG0RC_1RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_17316_12 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LE0LD_0RC---_1LF1LD_1RG0LC_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RE0RD_0LC---_1RF1RD_1LG0RC_1RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_17316_13 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LE0LD_0RC---_1LF1LE_1RG0LC_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RE0RD_0LC---_1RF1RE_1LG0RC_1RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_17316_14 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LE1LD_0RE---_1LF1LE_1RG0LC_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RE1RD_0LE---_1RF1RE_1LG0RC_1RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.
