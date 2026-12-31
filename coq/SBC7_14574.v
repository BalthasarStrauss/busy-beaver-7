(* SBC7_14574.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14574) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14574_00 : ~halts (TM_from_str "1RB0RB_1LC1LF_0RF0LD_1LE---_1RB0LG_1LD1RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_0LF0RD_1RE---_1LB0RG_1RD1LG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14574_01 : ~halts (TM_from_str "1RB0RB_1LC1LF_1LE0RD_1RA0LC_1LD0LG_1RF0LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_1RE0LD_1LA0RC_1RD0RG_1LF0RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14574_02 : ~halts (TM_from_str "1RB0RB_1LC1LF_1LE0RD_1RA0LC_1LD1LG_1RD0LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RF_1RE0LD_1LA0RC_1RD1RG_1LD0RC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14574_03 : ~halts (TM_from_str "1RB0RB_1LC1LF_1RC0LD_1RE0LA_1RB0LF_---0RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14574_04 : ~halts (TM_from_str "1RB0RB_1LC1LG_0LA1LD_0LE0LC_1LF1RA_0RB---_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RG_0RA1RD_0RE0RC_1RF1LA_0LB---_0LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14574_05 : ~halts (TM_from_str "1RB0RB_1LC1LG_0LA1LD_0LE0LC_1LF1RA_0RE---_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RG_0RA1RD_0RE0RC_1RF1LA_0LE---_0LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14574_06 : ~halts (TM_from_str "1RB0RB_1LC1LG_0LA1LD_0LE0LC_1LF1RA_1RG---_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RG_0RA1RD_0RE0RC_1RF1LA_1LG---_0LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14574_07 : ~halts (TM_from_str "1RB0RB_1LC1LG_0RE0RD_0RC1RC_0RF0LF_1LB---_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14574_08 : ~halts (TM_from_str "1RB0RB_1LC1LG_1RD0LC_0RE1RA_0LB1RF_0RB---_0RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14574_09 : ~halts (TM_from_str "1RB0RB_1LC1LG_1RD0LC_0RE1RA_0LB1RF_0RG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_14574_10 : ~halts (TM_from_str "1RB0RB_1LC1RC_1RG1RD_---0LE_1LA1LF_1LG0LE_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LC_1LG1LD_---0RE_1RA1RF_1RG0RE_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14574_11 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LD0RA_1RE1RF_0RB0LC_0LG---_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14574_12 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LD1RA_0RF0LE_0RB0LG_0LA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14574_13 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LD1RA_0RF0LE_0RB0RG_0LA0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14574_14 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LD1RA_0RF0LE_1RF1LC_0LA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
