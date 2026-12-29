(* SBC7_7986.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7986) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7986_00 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RG_0LE---_1RB1LF_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7986_01 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RG_0LE---_1RB1LF_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7986_02 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RG_0LE0RB_0RF1RF_0LA---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7986_03 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RG_0LE0RB_1RB1RF_0LA---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7986_04 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RG_0RE0RB_0LF1LF_0LA---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7986_05 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RG_0RE0RB_0LF1LF_0LA---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7986_06 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RG_0RE0RB_1RA1LF_0LA0RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_7986_07 : ~halts (TM_from_str "1RB1LD_0RC0LC_1RD0RA_0LE0LG_0LB1LF_0LA---_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_1LD0LA_0RE0RG_0RB1RF_0RA---_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_7986_08 : ~halts (TM_from_str "1RB1LD_0RC0LC_1RD0RA_0LE0LG_0LB1LF_0LA---_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_1LD0LA_0RE0RG_0RB1RF_0RA---_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_7986_09 : ~halts (TM_from_str "1RB1LD_0RC0LC_1RD0RA_0LE0LG_0LB1LF_0LA---_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_1LD0LA_0RE0RG_0RB1RF_0RA---_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_7986_10 : ~halts (TM_from_str "1RB1LD_0RC0LC_1RD0RA_0LE0LG_0LB1LF_0LA---_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_1LD0LA_0RE0RG_0RB1RF_0RA---_0LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_7986_11 : ~halts (TM_from_str "1RB1LD_0RC0LC_1RD0RA_0LE0LG_0LB1LF_0LA---_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_1LD0LA_0RE0RG_0RB1RF_0RA---_1RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_7986_12 : ~halts (TM_from_str "1RB1LD_0RC0LC_1RD0RA_0LE0LG_0LB1LF_0LA---_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_1LD0LA_0RE0RG_0RB1RF_0RA---_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7986_13 : ~halts (TM_from_str "1RB1LD_0RC0LC_1RD1RE_0LA1RG_0RF1LF_1RA0RB_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_7986_14 : ~halts (TM_from_str "1RB1LD_0RC0LD_0RD0RF_1RE0RB_0LA1LE_0RC1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.
