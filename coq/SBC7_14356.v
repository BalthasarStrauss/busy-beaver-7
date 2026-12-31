(* SBC7_14356.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14356) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14356_00 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LD---_0RE0RA_0LF1LC_1LA0RE_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_0RD---_0LE0LA_0RF1RC_1RA0LE_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14356_01 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0LA_1LE---_1LD1RF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_0LD0RA_1RE---_1RD1LF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14356_02 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0LA_1LE---_1LE1RF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_0LD0RA_1RE---_1RE1LF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14356_03 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0LB_0LE0RB_1LF0RA_0LG---_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=101 *)
Lemma sbc7_14356_04 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0LD_1LE---_0RC1LF_1LA0RC_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=101 *)
Lemma sbc7_14356_05 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0LD_1LE---_1RE1LF_1LA0RC_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14356_06 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0LG_1LE---_1LD1RF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_0LD0RG_1RE---_1RD1LF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14356_07 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0LG_1LE---_1LE1RF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LG_0LD0RG_1RE---_1RE1LF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14356_08 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0RB_1LE1RA_0LF---_0LA1RF_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14356_09 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0RD_0LE0RB_1LF0RA_0LG---_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14356_10 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD1LF_0LE0RB_1LF0RA_0LG---_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_14356_11 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD1RB_1LE0RA_1RF---_1LD1LC_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B C [1] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14356_12 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD1RE_1LE1RA_0LF---_0LA0RB_0LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14356_13 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD1RE_1LE1RA_0LF---_0LA0RB_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14356_14 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD1RE_1LE1RA_0LF---_0LA0RB_0LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
