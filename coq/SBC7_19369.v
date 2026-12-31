(* SBC7_19369.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19369) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19369_00 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LB_0LE---_1LF0LE_1RG0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19369_01 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LB_0LE---_1RG0LF_1LE0LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19369_02 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LC_0LE---_1RG0LF_1LE1RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19369_03 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LD_0LE---_1RG0LF_1LE1RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19369_04 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LE_0LA---_1LF0LE_1RG0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19369_05 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LE_0LE---_1LF0LE_1RG0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19369_06 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LE_0LE---_1RG0LF_1LE0LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19369_07 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LF_0LE---_1LF0LE_1RG0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19369_08 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LF_0LE---_1RG0LF_1LE0LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19369_09 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LF_1RE0RA_0LC---_1LC0LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19369_10 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LF_1RE0RA_0LF---_1LC0LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19369_11 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD1RC_0LE---_1LF0LE_1RG0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19369_12 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD1RC_0LE---_1RG0LF_1LE0LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19369_13 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD1RD_0LE---_1LF0LE_1RG0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19369_14 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD1RD_0LE---_1RG0LF_1LE0LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
