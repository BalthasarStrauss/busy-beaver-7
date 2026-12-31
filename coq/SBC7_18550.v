(* SBC7_18550.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18550) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18550_00 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RG_0LA---_1LF0LE_0LA0RB_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18550_01 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RG_0LA---_1LF1LC_0LA0RB_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18550_02 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RG_0LE---_1LF0LE_0LA0RB_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18550_03 : ~halts (TM_from_str "1RB0LE_0RC0RB_0LD1LG_1RE0LA_0RF1LC_1LC1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18550_04 : ~halts (TM_from_str "1RB0LE_0RC0RB_0LD1RG_1RE0LA_0RF1LC_1LC1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18550_05 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RA_1RE---_1LD1LF_1RC0LG_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18550_06 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA0LF_1RC0LG_1RE---_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18550_07 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA0LF_1RC0LG_1RE---_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18550_08 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA0LF_1RC0LG_1RE---_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18550_09 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA1RC_1LF0LG_1RD---_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18550_10 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA1RC_1LF0LG_1RD---_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18550_11 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA1RC_1LF0LG_1RD---_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18550_12 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA---_0RC0LB_1RG1RD_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18550_13 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA---_0RC0LE_1RG1RD_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18550_14 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA---_0RC0LG_1RB1RD_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
