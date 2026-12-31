(* SBC7_15614.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15614) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_15614_00 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LC_0LE0LB_1RC---_1RG0LE_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RC_0RE0RB_1LC---_1LG0RE_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_15614_01 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LC_1LE0LB_0LB---_1RG1LE_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RC_1RE0RB_0RB---_1LG1RE_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_15614_02 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LC_1LE0RF_0LB---_1RG1LE_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RC_1RE0LF_0RB---_1LG1RE_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15614_03 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LE_0RC0LB_0LF---_1RG0LC_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RE_0LC0RB_0RF---_1LG0RC_0LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15614_04 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1RC_1RC1LE_1LB0LD_1LD0RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1LC_1LC1RE_1RB0RD_1RD0LG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15614_05 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1RE_1RA0RB_0LB0LE_0RG0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15614_06 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1RE_1RA0RG_0LB0LE_0RD0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15614_07 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1RE_1RA1LG_0LB0LE_0RD0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15614_08 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1RE_1RA1RG_0LB0LE_0RD0RB_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15614_09 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1RE_1RE0RB_0LB0LE_0RG0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_15614_10 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1RG_1LE1LG_0LB---_1RA0LE_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1LG_1RE1RG_0RB---_1LA0RE_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D A [1] [1] [1;0] [1] [1;1;0;0;1;1] [1;1;1;0;1;1] [1;0;1;0;1;0] [1;1;1] [1;0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15614_11 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RA0LD_0RE1RG_0LB---_1RD0RF_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15614_12 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD---_1LB0LE_1RF1LD_1LE0LG_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD---_1RB0RE_1LF1RD_1RE0RG_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15614_13 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD---_1RF1LE_1LB0LD_1LD0LG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD---_1LF1RE_1RB0RD_1RD0RG_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=11001 d1=10001 d1a=1 *)
Lemma sbc7_15614_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD0LG_1RA1RE_1LB1LB_---0RC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD0RG_1LA1LE_1RB1RB_---0LC_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [1;1;0;0;1] [1;0;0;0;1] [1;1;1;0;0] [1] [1;1;0;0;1] 15000%N. Qed.
