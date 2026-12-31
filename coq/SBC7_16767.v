(* SBC7_16767.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16767) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16767_00 : ~halts (TM_from_str "1RB1RC_1LA1LF_---0RD_0LE1RG_1LB0LB_0LE0LA_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RF_---0LD_0RE1LG_1RB0RB_0RE0RA_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16767_01 : ~halts (TM_from_str "1RB1RC_1LA1LF_---0RD_0LE1RG_1LB0LB_0LE0LA_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RF_---0LD_0RE1LG_1RB0RB_0RE0RA_0LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16767_02 : ~halts (TM_from_str "1RB1RC_1LA1LF_---0RD_0LE1RG_1LB0RA_0LG0LA_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RF_---0LD_0RE1LG_1RB0LA_0RG0RA_1LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16767_03 : ~halts (TM_from_str "1RB1RC_1LA1LF_---0RD_0LE1RG_1LE1LF_0LG0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RF_---0LD_0RE1LG_1RE1RF_0RG0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16767_04 : ~halts (TM_from_str "1RB1RC_1LA1LF_---0RD_0LE1RG_1RD1LB_0LG0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RF_---0LD_0RE1LG_1LD1RB_0RG0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16767_05 : ~halts (TM_from_str "1RB1RC_1LA1LF_---0RD_1LD1RE_0RG0LB_0LE0LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RF_---0LD_1RD1LE_0LG0RB_0RE0RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16767_06 : ~halts (TM_from_str "1RB1RC_1LA1LF_---0RD_1LE0RE_0LB0RA_0LG1RF_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RF_---0LD_1RE0LE_0RB0LA_0RG1LF_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16767_07 : ~halts (TM_from_str "1RB1RC_1LA1LF_---0RD_1LE0RE_0LB0RA_0LG1RG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RF_---0LD_1RE0LE_0RB0LA_0RG1LG_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16767_08 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RD1LC_1RG0RE_0RA0LB_---0LG_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16767_09 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RD1LD_1RG0RE_0RA0LB_---0LG_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_16767_10 : ~halts (TM_from_str "1RB1RC_1LA1LG_0RF1LD_0RA0LE_0LF0LB_1RD0LA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D C [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16767_11 : ~halts (TM_from_str "1RB1RC_1LA1LG_0RG1RD_1LE---_1RG0LF_0RG1LE_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_16767_12 : ~halts (TM_from_str "1RB1RC_1LA1LG_1RD1RD_1LE0RA_---1LF_0LB0LB_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1LD1LD_1RE0LA_---1RF_0RB0RB_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [1] [1;0;1] [1] [0;1;0;1;1;1] [1;1;0;1;1;1] [1;0;1;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=1 *)
Lemma sbc7_16767_13 : ~halts (TM_from_str "1RB1RC_1LA1RA_0RG0RD_1LE1LE_0LF0RB_1LA1LD_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A C [1] [1] [0;1;1] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16767_14 : ~halts (TM_from_str "1RB1RC_1LA1RC_1RF1LD_0RA0LE_0LC1LA_1RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
