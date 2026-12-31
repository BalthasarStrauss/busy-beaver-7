(* SBC7_16178.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16178) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16178_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RD_0LA1RD_1LF0RB_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LD_0RA1LD_1RF0LB_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16178_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RD_1LA0LB_1LF1LB_0LA1LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LD_1RA0RB_1RF1RB_0RA1RF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16178_02 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RD_1LA0LB_1LF1LG_0LA1LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LD_1RA0RB_1RF1RG_0RA1RF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16178_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RD_1LA0LB_1RF1LB_0LA1LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LD_1RA0RB_1LF1RB_0RA1RF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16178_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RD_1LA0LB_1RF1LG_0LA1LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LD_1RA0RB_1LF1RG_0RA1RF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16178_05 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RE_0LA---_0LF1LB_0RB1RA_0LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16178_06 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RE_0LA---_0LF1LB_0RB1RA_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16178_07 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RE_0LA---_0LF1LB_0RD1RA_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16178_08 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RE_0LA---_0LF1LB_1RG1RA_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16178_09 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RE_0LA---_0LF1LF_0RB1RA_0LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16178_10 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RE_0LA---_0LF1LF_0RB1RA_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16178_11 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RF_0LA0RB_0LA0RG_0RD1LB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16178_12 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RF_0LA0RB_0LA1LB_0RD0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16178_13 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RF_0LA0RB_0LA1LB_0RD1LB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16178_14 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RF_0LA0RB_0LA1RB_0RD1RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
