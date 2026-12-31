(* SBC7_14793.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14793) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1101 *)
Lemma sbc7_14793_00 : ~halts (TM_from_str "1RB0RD_1RC1LD_0LB0RG_0RC1LE_0RE0LF_1LB---_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14793_01 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD---_0LE1RF_0RF0LG_1LG1LA_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD---_0RE1LF_0LF0RG_1RG1RA_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14793_02 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD0LA_1LE0RF_0LB0LG_0LB1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD0RA_1RE0LF_0RB0RG_0RB1LC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14793_03 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD0LE_1LE0LF_0LB1RG_0RB---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD0RE_1RE0RF_0RB1LG_0LB---_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14793_04 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1LA_1LE0LF_0LB0RG_0RB---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1RA_1RE0RF_0RB0LG_0LB---_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14793_05 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1LA_1LE0LF_0LB1RD_0RB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1RA_1RE0RF_0RB1LD_0LB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14793_06 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1LA_1LE0LF_0LB1RF_0RB0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1RA_1RE0RF_0RB1LF_0LB0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14793_07 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1LA_1LE0LF_0LB1RG_0RB---_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1RA_1RE0RF_0RB1LG_0LB---_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14793_08 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1LA_1LE0LF_0LB1RG_0RB0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1RA_1RE0RF_0RB1LG_0LB0RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14793_09 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LB0RE_0LA1LE_1RA0LF_1LG0RC_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14793_10 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LC1RA_1LE0RE_0LB0RF_0LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_1RC1LA_1RE0LE_0RB0LF_0RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_14793_11 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LD0LG_1RA0LE_0LC1LF_0RA0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_1RD0RG_1LA0RE_0RC1RF_0LA0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_14793_12 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LD0LG_1RA0LE_1RG1LF_0RA0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_1RD0RG_1LA0RE_1LG1RF_0LA0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=100 d1a=- *)
Lemma sbc7_14793_13 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LD1RA_0LD1LE_0LF0LB_1LG0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_1RD1LA_0RD1RE_0RF0RB_1RG0LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B E [1] [0] [1] [0] [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=100 d1a=- *)
Lemma sbc7_14793_14 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LD1RA_0LD1LE_0LF0LB_1LG0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_1RD1LA_0RD1RE_0RF0RB_1RG0LB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B E [1] [0] [1] [0] [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.
