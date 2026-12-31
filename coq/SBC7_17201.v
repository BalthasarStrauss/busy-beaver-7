(* SBC7_17201.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17201) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17201_00 : ~halts (TM_from_str "1RB1RF_1LC1LE_0LD1LC_1RE0LB_1RA0LG_1LE0LE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_0RD1RC_1LE0RB_1LA0RG_1RE0RE_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17201_01 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RB0LD_1LB1LG_0LC1RF_0LD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LB0RD_1RB1RG_0RC1LF_0RD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17201_02 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RB0LD_1LB1LG_0LC1RF_0LF0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LB0RD_1RB1RG_0RC1LF_0RF0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17201_03 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RB0LD_1LB1LG_0LC1RF_0LF0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LB0RD_1RB1RG_0RC1LF_0RF0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_17201_04 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RF1LD_0LE0RC_0LB0RA_1LB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LF1RD_0RE0LC_0RB0LA_1RB0LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [0] [1] [1;0;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_17201_05 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RF1LD_0LE0RC_0LB0RE_1LB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LF1RD_0RE0LC_0RB0LE_1RB0LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [0] [1] [1;0;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17201_06 : ~halts (TM_from_str "1RB1RF_1LC1LF_---1LD_1LE0LG_1RF1RG_0LD0RA_0RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_---1RD_1RE0RG_1LF1LG_0RD0LA_0LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17201_07 : ~halts (TM_from_str "1RB1RF_1LC1LF_---1LD_1LE0LG_1RF1RG_0LD0RA_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_---1RD_1RE0RG_1LF1LG_0RD0LA_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17201_08 : ~halts (TM_from_str "1RB1RF_1LC1LF_---1RD_0RE0LD_1LF0RA_1LG0RC_1RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17201_09 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LD0LB_1LE---_1RA0LG_0LE0RF_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RD0RB_1RE---_1LA0RG_0RE0LF_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17201_10 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LD0LB_1LE---_1RA0LG_0LE0RF_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RD0RB_1RE---_1LA0RG_0RE0LF_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17201_11 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LF1RD_---0RE_0LC0RG_1RG1LC_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17201_12 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RA0LD_0LE0LB_1RC0LA_0RE0LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17201_13 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RA0LD_0LE0LB_1RC0LA_0RE0RG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17201_14 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RA0LD_0LE0LB_1RC0LA_0RE0RG_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.
