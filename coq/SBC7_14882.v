(* SBC7_14882.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14882) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14882_00 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RG_0LA0RB_0LF---_0LB1RD_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14882_01 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RG_0LA0RB_0LF---_1RE0LB_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_14882_02 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RG_1LB---_0LF0LA_0LD0LB_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RE_1RD1LG_1RB---_0RF0RA_0RD0RB_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_14882_03 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RG_1LB---_0LF0LA_0LD0LB_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RE_1RD1LG_1RB---_0RF0RA_0RD0RB_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14882_04 : ~halts (TM_from_str "1RB0RE_0RC1LF_0LD0LG_0RE0LG_1RF---_0RG1RA_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14882_05 : ~halts (TM_from_str "1RB0RE_0RC1LF_0LD0LG_0RE1LB_1RF---_0RG1RA_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14882_06 : ~halts (TM_from_str "1RB0RE_0RC1LF_0LD0RG_1LA1RB_0LC0RB_0RD0LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14882_07 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD0LF_0LA0RB_0LC---_0RG0RD_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14882_08 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD0LF_0LA1RC_0LC0RB_0RG0RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14882_09 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD0RD_0LA0RD_0LF0LE_1LG---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD0LD_0RA0LD_0RF0RE_1RG---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14882_10 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RA_0LA---_0LF0RG_0LG0RE_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14882_11 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RA_0LA---_0LF0RG_0LG1LC_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14882_12 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RA_0LA0LF_0LC0RB_0RG0RE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14882_13 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RA_0LA0LG_0LC0RB_---0RE_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14882_14 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RA_0LA0RB_0LC---_0LG0RD_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
