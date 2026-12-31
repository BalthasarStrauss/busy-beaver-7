(* SBC7_20281.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20281) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20281_00 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_1RE0LG_1RA1LE_0RB0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20281_01 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RF0LD_1LE1RD_1RA0LD_1RG---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20281_02 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RF0LD_1RA0LE_1LD1RE_1RG---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_20281_03 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RG1LD_1LE1LB_0RA1RC_---0LE_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_0LG1RD_1RE1RB_0LA1LC_---0RE_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20281_04 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LA1LD_1LE0LB_1RA0RC_0RE0RA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20281_05 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LE1LD_1LE---_1RF1LB_1LC0RA_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RE1RD_1RE---_1LF1RB_1RC0LA_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20281_06 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RE1LD_1LE0LG_1RA0RC_1RE0RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20281_07 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RF1LD_1LE0RA_0LC0LB_0RA1LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LF1RD_1RE0LA_0RC0RB_0LA1RD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=110 d1a=- *)
Lemma sbc7_20281_08 : ~halts (TM_from_str "1RB1RF_0LC0RA_0LE0LD_1LB0RB_1RE1LB_1LE0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LA_0RE0RD_1RB0LB_1LE1RB_1RE0LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0] [0] [1;0;0] [1;1;0] [0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=110 d1a=- *)
Lemma sbc7_20281_09 : ~halts (TM_from_str "1RB1RF_0LC0RA_0LE0LD_1RC0RB_1RE1LB_1LE0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LA_0RE0RD_1LC0LB_1LE1RB_1RE0LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0] [0] [1;0;0] [1;1;0] [0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=110 d1a=- *)
Lemma sbc7_20281_10 : ~halts (TM_from_str "1RB1RF_0LC0RA_0LE0LD_1RC0RB_1RE1LB_1LE1RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LA_0RE0RD_1LC0LB_1LE1RB_1RE1LG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0] [0] [1;0;0] [1;1;0] [0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_20281_11 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LD1RD_1LE0RE_1RA0LB_0LD0RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [1] [0] [1] [0;0;1;1] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_20281_12 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LD1RD_1LE0RE_1RA0LB_0LD1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [1] [0] [1] [0;0;1;1] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_20281_13 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LD1RD_1LE0RE_1RA0LB_0LD1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_20281_14 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LD1RD_1LE0RE_1RA0LB_0LD1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A D [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.
