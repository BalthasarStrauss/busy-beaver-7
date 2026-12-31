(* SBC7_13218.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13218) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13218_00 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA0RF_0RD1LG_0RC---_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13218_01 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA0RF_0RD1RD_1LA---_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13218_02 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA1LF_0RF0LD_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13218_03 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA1RA_0RF---_1RA0RB_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13218_04 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA1RF_0RD1RB_0LF0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13218_05 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA1RF_0RF0LD_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13218_06 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RF_0RD1LE_0LA0RG_0RE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13218_07 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD0RC_1LE1RB_1RF0LF_0LA---_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_13218_08 : ~halts (TM_from_str "1RB0LB_0RC0RA_0LD1RF_1LE0LB_0LA1LE_1RG1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_0RD1LF_1RE0RB_0RA1RE_1LG1LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_13218_09 : ~halts (TM_from_str "1RB0LB_0RC0RA_0LD1RG_1RE0LB_0LF---_0LA1LF_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_0RD1LG_1LE0RB_0RF---_0RA1RF_1LF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13218_10 : ~halts (TM_from_str "1RB0LB_0RC0RA_1LD1RE_0LA0LE_1RF0LG_1RC0RD_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13218_11 : ~halts (TM_from_str "1RB0LB_0RC0RA_1RD0LE_0RE0LB_1LF---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13218_12 : ~halts (TM_from_str "1RB0LB_0RC0RD_1RD1RF_0LD1LE_0LA---_1LC0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13218_13 : ~halts (TM_from_str "1RB0LB_0RC0RE_0LD1RA_1RE0RF_1LF---_0RG0LA_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13218_14 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RF_1LF---_0RG0RB_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
