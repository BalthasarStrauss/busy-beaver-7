(* SBC7_14743.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14743) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14743_00 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE---_1RG0LF_0RC0LG_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14743_01 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE---_1RG0LF_0RC0LG_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14743_02 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE0LG_0LF0RD_1RC0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14743_03 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE0LG_1LF1RF_0LA1RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14743_04 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE1RC_0LF0RD_1LG0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14743_05 : ~halts (TM_from_str "1RB0RD_0RC0RB_1RD1RA_1LC0LE_---1LF_0LA0LG_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14743_06 : ~halts (TM_from_str "1RB0RD_0RC0RB_1RD1RA_1LC0LE_---1LF_0LA0LG_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14743_07 : ~halts (TM_from_str "1RB0RD_0RC0RB_1RD1RA_1LC0LE_---1LF_0LA1LG_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14743_08 : ~halts (TM_from_str "1RB0RD_0RC0RB_1RD1RA_1LC0LE_---1LF_0LA1LG_0RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=0010 d1a=1 *)
Lemma sbc7_14743_09 : ~halts (TM_from_str "1RB0RD_0RC0RD_0LD1RF_1LE0LG_0LF0LE_0RA1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LD_0RD1LF_1RE0RG_0RF0RE_0LA1RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F E [0] [0] [1;0] [0] [0;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14743_10 : ~halts (TM_from_str "1RB0RD_0RC0RD_1RD0RG_1LE0RF_0LB0LF_0LA0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C D [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14743_11 : ~halts (TM_from_str "1RB0RD_0RC0RD_1RD0RG_1LE0RF_0LB0LF_0LA0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C D [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14743_12 : ~halts (TM_from_str "1RB0RD_0RC0RE_1LD0LC_0LE0LF_0RG1RB_1RG1LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G A [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14743_13 : ~halts (TM_from_str "1RB0RD_0RC0RE_1LD0LC_0LE1LF_0RG1RB_1RA1RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14743_14 : ~halts (TM_from_str "1RB0RD_0RC0RE_1LD1RF_0LE0LG_0RF1LC_0LA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LE_1RD1LF_0RE0RG_0LF1RC_0RA0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
