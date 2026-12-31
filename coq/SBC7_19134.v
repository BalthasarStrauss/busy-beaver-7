(* SBC7_19134.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19134) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19134_00 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RA0LD_1LE---_1LF0LF_0LC0RG_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_0LA0RD_1RE---_1RF0RF_0RC0LG_0RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19134_01 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RA0LD_1LE---_1RA0LF_0LC0LB_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_0LA0RD_1RE---_1LA0RF_0RC0RB_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19134_02 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RA0LD_1LE---_1RA0LF_0LC1RB_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_0LA0RD_1RE---_1LA0RF_0RC1LB_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_19134_03 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RD1LB_0RF0LE_1RC0LA_0LA0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_0LD1RB_0LF0RE_1LC0RA_0RA0RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_19134_04 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RE0LD_1LB1LB_1RA1LE_1LD0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_0LE0RD_1RB1RB_1LA1RE_1RD0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19134_05 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_0LA0RE_1RA1RA_0RD---_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19134_06 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_0LA0RE_1RA1RF_0RD0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19134_07 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_1LC0RE_1RA1RC_0RD1RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19134_08 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_1LC0RE_1RA1RC_0RD1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19134_09 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LC_1LD0RE_1RA0LB_0RB---_0RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_19134_10 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RE0LD_1LB0LG_---0RA_1RE1LC_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_1LE0RD_1RB0RG_---0LA_1LE1RC_0LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_19134_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LD_1LE0RC_0LF0LC_0RG0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RD_1RE0LC_0RF0RC_0LG0RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19134_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0RD_1RA0LC_1LD0RB_1RG---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0LD_1LA0RC_1RD0LB_1LG---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19134_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0RD_1RA0LC_1LD0RB_1RG---_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0LD_1LA0RC_1RD0LB_1LG---_1RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19134_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0RD_1RA0LC_1LD0RB_1RG---_1LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0LD_1LA0RC_1RD0LB_1LG---_1RG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
