(* SBC7_19629.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19629) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19629_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD0LA_0LE1LF_---0LA_1LG1RB_0LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F B [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19629_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD0LA_0LE1LF_---0LA_1LG1RB_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F B [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19629_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD1LC_0LE0RA_---1LC_0RG0LC_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19629_03 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD1LC_1LE1RB_0RG0LA_1RE1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19629_04 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD1LC_1LE1RB_0RG0LA_1RE1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19629_05 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD1LC_1LE1RB_1RG0LA_1RE1RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19629_06 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD1LC_1LE1RB_1RG0LA_1RE1RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19629_07 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD1LC_1LE1RB_1RG0LA_1RE1RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19629_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD1LC_1LE1RB_1RG0LA_1RE1RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19629_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD1LG_0LE1LF_---0LA_1LG1RB_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F B [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_19629_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RF_0LA0LE_1LC1RA_1RD0RF_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [1] [1] [0;1] [1] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_19629_11 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RF_0LA0LE_1LC1RA_1RD0RF_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [1] [1] [0;1] [1] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_19629_12 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA1RE_0LE1LE_1LC0RF_0RB0RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_19629_13 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA1RE_0LF0LA_1LA0LG_0LE---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA1LE_0RF0RA_1RA0RG_0RE---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19629_14 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD---_0RD0LE_1LA0RF_0RB1LA_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
