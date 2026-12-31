(* SBC7_15619.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15619) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15619_00 : ~halts (TM_from_str "1RB1LC_1LA1LF_0RD---_0RF0RE_0LB1LD_1LG1RD_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0LD---_0LF0LE_0RB1RD_1RG1LD_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15619_01 : ~halts (TM_from_str "1RB1LC_1LA1LF_1LD0LA_1LE0RB_1RD0LF_0RE1RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_1RD0RA_1RE0LB_1LD0RF_0LE1LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15619_02 : ~halts (TM_from_str "1RB1LC_1LA1LF_1LD0LE_1RE---_0LG0RF_1LG0RG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_1RD0RE_1LE---_0RG0LF_1RG0LG_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15619_03 : ~halts (TM_from_str "1RB1LC_1LA1LF_1LD1LG_0LE0LC_1LA0RA_0LE1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_1RD1RG_0RE0RC_1RA0LA_0RE1LF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=101011 d1a=1 *)
Lemma sbc7_15619_04 : ~halts (TM_from_str "1RB1LC_1LA1LF_1RD---_1RF0RE_0RF0LF_1LB1RG_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_1LD---_1LF0LE_0LF0RF_1RB1LG_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F F B [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15619_05 : ~halts (TM_from_str "1RB1LC_1LA1LG_0RC0LD_1LE0LA_0RF1RE_1LB1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_0LC0RD_1RE0RA_0LF1LE_1RB1RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_15619_06 : ~halts (TM_from_str "1RB1LC_1LA1LG_1LD0RE_0LE0LB_1RF0LC_0RC1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_1RD0LE_0RE0RB_1LF0RC_0LC1LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15619_07 : ~halts (TM_from_str "1RB1LC_1LA1LG_1LD0RG_1RE0RA_0RF1RF_1RA0RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15619_08 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0RD_1RE0RB_1LF0LE_---1LG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD0LD_1LE0LB_1RF0RE_---1RG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15619_09 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_0LE0LE_1LF---_0RG0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_0RE0RE_1RF---_0LG0LG_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15619_10 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD---_1LA0RG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD---_1RA0LG_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15619_11 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_0RF---_0RB0RG_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_0LF---_0LB0LG_0RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15619_12 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_0RF---_0RB0RG_0LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_0LF---_0LB0LG_0RG1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15619_13 : ~halts (TM_from_str "1RB1LC_1LA1RC_0LD0RC_0LE0RE_1RF1RB_0RG0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LC_0RD0LC_0RE0LE_1LF1LB_0LG0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15619_14 : ~halts (TM_from_str "1RB1LC_1LA1RC_0RD0LC_0RE0LE_1LF1LA_0LG0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
