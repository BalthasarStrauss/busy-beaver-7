(* SBC7_16766.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16766) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16766_00 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RG0LD_1RF1LA_0RA0LD_0RB---_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16766_01 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RG0RD_1LA---_1RA0LF_0RE1LG_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16766_02 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RG0RD_1LA---_1RA0LF_0RE1LG_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16766_03 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RG1RD_0RB---_1RA0LF_0LA1LG_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G C E [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16766_04 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RG1RD_1LE---_1RA0LF_0RE1LG_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16766_05 : ~halts (TM_from_str "1RB1RC_1LA1LE_1LB0RD_0LC1RF_0LF0LA_0RG0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_1RB0LD_0RC1LF_0RF0RA_0LG0RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16766_06 : ~halts (TM_from_str "1RB1RC_1LA1LE_1LB0RD_0LC1RF_0LF0LG_0RA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_1RB0LD_0RC1LF_0RF0RG_0LA0RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16766_07 : ~halts (TM_from_str "1RB1RC_1LA1LE_1LB0RD_0LC1RF_0LF0LG_0RG0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_1RB0LD_0RC1LF_0RF0RG_0LG0RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16766_08 : ~halts (TM_from_str "1RB1RC_1LA1LE_1LB0RD_0LC1RF_0LF1LG_0RA0LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_1RB0LD_0RC1LF_0RF1RG_0LA0RB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16766_09 : ~halts (TM_from_str "1RB1RC_1LA1LE_1LB0RD_0RB1RG_0LG1LF_0LA---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_1RB0LD_0LB1LG_0RG1RF_0RA---_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G E C [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16766_10 : ~halts (TM_from_str "1RB1RC_1LA1LE_1RF0LD_0RE0LB_0LC0RA_0RG---_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_1LF0RD_0LE0RB_0RC0LA_0LG---_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [0] [1] [1;1;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16766_11 : ~halts (TM_from_str "1RB1RC_1LA1LE_1RF0LD_0RG0LB_0LC0RA_0RG---_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_1LF0RD_0LG0RB_0RC0LA_0LG---_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [0] [1] [1;1;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16766_12 : ~halts (TM_from_str "1RB1RC_1LA1LE_1RF0LD_1RF0LB_0LC0RA_0RG---_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_1LF0RD_1LF0RB_0RC0LA_0LG---_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [0] [1] [1;1;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16766_13 : ~halts (TM_from_str "1RB1RC_1LA1LF_---0RD_0LE1RG_1LB---_0LG0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RF_---0LD_0RE1LG_1RB---_0RG0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16766_14 : ~halts (TM_from_str "1RB1RC_1LA1LF_---0RD_0LE1RG_1LB0LB_0LE0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RF_---0LD_0RE1LG_1RB0RB_0RE0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
