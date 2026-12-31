(* SBC7_16918.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16918) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16918_00 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1LF_1RA0RB_0RD0RA_1RG---_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16918_01 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1LF_1RA0RB_0RF0RA_0RG---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16918_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1LG_1RA0RB_0RF0RA_0RD---_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16918_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1LG_1RA0RB_0RF0RA_0RD0LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16918_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1LG_1RA0RB_0RF0RA_1RA0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16918_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1LG_1RA0RB_1RF0RA_1RA0LD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16918_06 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1RD_0RA1LF_0LC0LD_0LE0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB1RC_1RD1LD_0LA1RF_0RC0RD_0RE0RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16918_07 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1RD_0RA1LF_0LC0LD_0LE0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB1RC_1RD1LD_0LA1RF_0RC0RD_0RE0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16918_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1RD_0RA1LF_0RA0LD_0LE0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB1RC_1RD1LD_0LA1RF_0LA0RD_0RE0RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16918_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1RD_0RA1LF_0RA0LD_0LE0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB1RC_1RD1LD_0LA1RF_0LA0RD_0RE0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16918_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1RF_1RA0RB_0RD0RA_0RB1LG_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16918_11 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1RF_1RA0RB_0RF0RA_0RD1LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16918_12 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1RF_1RA0RB_0RF0RA_0RD1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16918_13 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_0RG---_0LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16918_14 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_1LE0LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
