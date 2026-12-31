(* SBC7_16850.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16850) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16850_00 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD0RA_0LE0RC_0LF0LD_1RF1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16850_01 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD0RG_0LE0LC_0RA0LF_1LD1RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16850_02 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD1RE_0LE---_0RF0LB_0LA0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16850_03 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD1RE_0LE0LB_0RG1RF_0LD---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16850_04 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD1RE_0LE0LE_0RF0LB_0LA0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16850_05 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD1RF_0LE0RB_1RB0LB_0RD0LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16850_06 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD1RF_0LE0RB_1RB0LB_0RD0LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16850_07 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD1RF_0LE0RB_1RB0LB_0RD1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16850_08 : ~halts (TM_from_str "1RB1RD_0RC1RG_1RD0LE_1RE1RF_1LC1LB_1RB---_1LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16850_09 : ~halts (TM_from_str "1RB1RD_1LB0LC_0RD0LA_0LE0RF_1RF0LA_0RG---_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16850_10 : ~halts (TM_from_str "1RB1RD_1LB0LC_0RD0LA_0LE0RF_1RF0LF_0RG---_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16850_11 : ~halts (TM_from_str "1RB1RD_1LB0LC_0RD0LG_1LE0RE_0LF0RE_1RC0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RB0RC_0LD0RG_1RE0LE_0RF0LE_1LC0RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16850_12 : ~halts (TM_from_str "1RB1RD_1LB0LC_0RD1RD_0LE0RF_1RF0LA_0RG---_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16850_13 : ~halts (TM_from_str "1RB1RD_1LB0LC_1RD0LA_0RE---_0RF1LF_0RG1LA_1LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16850_14 : ~halts (TM_from_str "1RB1RD_1LB0LC_1RD0LA_0RE---_0RF1RA_0RG1LA_1LE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
