(* SBC7_16995.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16995) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16995_00 : ~halts (TM_from_str "1RB1RE_0RC0LE_1RD0LF_1LB1RG_1LC---_0LB0RF_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1LD0RF_1RB1LG_1RC---_0RB0LF_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16995_01 : ~halts (TM_from_str "1RB1RE_0RC0LE_1RD1RA_0LA1LD_1LF0RG_0RD0RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_16995_02 : ~halts (TM_from_str "1RB1RE_0RC0LE_1RD1RF_1LB0LA_0LF0LG_0RA1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1LD1LF_1RB0RA_0RF0RG_0LA1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [1;0;0;1] [1;0;0;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16995_03 : ~halts (TM_from_str "1RB1RE_0RC0LE_1RD1RG_0LA1LD_1LF---_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16995_04 : ~halts (TM_from_str "1RB1RE_0RC0LE_1RD1RG_1RE0LG_1LF---_0LA0RB_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16995_05 : ~halts (TM_from_str "1RB1RE_0RC0LE_1RD1RG_1RE0LG_1LF---_0LA0RB_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16995_06 : ~halts (TM_from_str "1RB1RE_0RC0LE_1RD1RG_1RE1LC_1LF---_0LA0RB_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16995_07 : ~halts (TM_from_str "1RB1RE_0RC0LF_0LD1LD_0RE---_1LF1RA_0LA0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_16995_08 : ~halts (TM_from_str "1RB1RE_0RC0LF_0LD1RA_0LA1LG_1RF---_1LD1RA_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16995_09 : ~halts (TM_from_str "1RB1RE_0RC0LF_0LD1RA_0RE---_1LF---_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16995_10 : ~halts (TM_from_str "1RB1RE_0RC0LF_0LD1RA_0RE---_1LF1LB_0LA0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16995_11 : ~halts (TM_from_str "1RB1RE_0RC0LF_0LD1RA_0RE---_1LF1RA_0LA0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16995_12 : ~halts (TM_from_str "1RB1RE_0RC0LF_0LD1RA_0RE0LB_1LF---_0LA0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16995_13 : ~halts (TM_from_str "1RB1RE_0RC0LF_0LD1RA_0RE0LD_1LF---_0LA0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16995_14 : ~halts (TM_from_str "1RB1RE_0RC0LF_0LD1RA_0RE1LF_1LF---_0LA0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
