(* SBC7_19947.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19947) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_19947_00 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD0RE_1LE0RA_0RB0LF_1LD1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RA_1LD0LE_1RE0LA_0LB0RF_1RD1RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_19947_01 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD1RB_0LE1LG_0LA1LF_1LA---_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RA_1LD1LB_0RE1RG_0RA1RF_1RA---_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_19947_02 : ~halts (TM_from_str "1RB1LG_0RC0LB_0LD0RE_1LE0LA_1RA1LF_0RD1LA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_0RD0LE_1RE0RA_1LA1RF_0LD1RA_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B A [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19947_03 : ~halts (TM_from_str "1RB1LG_0RC0LB_0LD1RD_1LE0RA_1RF1LF_1LB0LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_0RD1LD_1RE0LA_1LF1RF_1RB0RA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19947_04 : ~halts (TM_from_str "1RB1LG_0RC0LB_0LD1RD_1LE0RA_1RF1LF_1LB0LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_0RD1LD_1RE0LA_1LF1RF_1RB0RA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19947_05 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD0RF_1LE---_0LA1RB_0RE1LF_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD0LF_1RE---_0RA1LB_0LE1RF_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19947_06 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD0RF_1LE---_0LA1RB_0RE1RB_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD0LF_1RE---_0RA1LB_0LE1LB_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [0] [1] [0;1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19947_07 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD1RA_0LE---_1RB0LF_1LD1LG_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD1LA_0RE---_1LB0RF_1RD1RG_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A B G [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19947_08 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD1RA_0LE0LB_0LA0LF_1RA1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD1LA_0RE0RB_0RA0RF_1LA1RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B C [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19947_09 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD1RA_0LE0LB_0LA0LF_1RF1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD1LA_0RE0RB_0RA0RF_1LF1RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B C [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19947_10 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD1RA_0LE0LB_1RB0LF_0LB1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD1LA_0RE0RB_1LB0RF_0RB1RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A B C [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19947_11 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD1RA_0LE0LB_1RB0LF_1LD1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD1LA_0RE0RB_1LB0RF_1RD1RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A B C [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19947_12 : ~halts (TM_from_str "1RB1LG_0RC0LC_0LD0RE_1RE0LF_1LD0RB_0LA0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0RD0LE_1LE0RF_1RD0LB_0RA0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A D [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19947_13 : ~halts (TM_from_str "1RB1LG_0RC0LC_0LD1RE_1RE1LF_0RF0LA_1LC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RC_0RD1LE_1LE1RF_0LF0RA_1RC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19947_14 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0LD_1LE1RA_1RF1LF_---1RD_0LC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
