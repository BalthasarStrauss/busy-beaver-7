(* SBC7_16927.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16927) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16927_00 : ~halts (TM_from_str "1RB1RE_0LC0RB_1LA0LD_1LC0RA_---0RF_1RG1RD_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16927_01 : ~halts (TM_from_str "1RB1RE_0LC0RB_1LG1RD_0RE0LE_1LF1RA_0LA0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16927_02 : ~halts (TM_from_str "1RB1RE_0LC0RC_---0RD_0LE0RG_1LF1LC_1LG0LA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LC_---0LD_0RE0LG_1RF1RC_1RG0RA_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16927_03 : ~halts (TM_from_str "1RB1RE_0LC0RC_0RD1RC_1LE0RA_0LF---_1LG0LB_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16927_04 : ~halts (TM_from_str "1RB1RE_0LC0RC_0RD1RC_1LE1RA_0LF---_1RB0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16927_05 : ~halts (TM_from_str "1RB1RE_0LC0RC_0RD1RC_1LE1RA_0LF---_1RG0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16927_06 : ~halts (TM_from_str "1RB1RE_0LC0RC_0RD1RC_1LE1RA_0LF0RG_1RB1LE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16927_07 : ~halts (TM_from_str "1RB1RE_0LC0RC_0RD1RC_1LE1RA_0LF0RG_1RC1LE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16927_08 : ~halts (TM_from_str "1RB1RE_0LC0RC_0RG1LD_0RA0RB_0LF---_1RC0LC_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16927_09 : ~halts (TM_from_str "1RB1RE_0LC0RC_1LD0RD_1LA0RE_0LA0LF_0LG1LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LC_1RD0LD_1RA0LE_0RA0RF_0RG1RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16927_10 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RE1LD_0LE1LG_0RF0LB_1LB1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LC_1LE1RD_0RE1RG_0LF0RB_1RB1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16927_11 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RE1LD_0LE1LG_0RF0LB_1LB1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LC_1LE1RD_0RE1RG_0LF0RB_1RB1LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16927_12 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RG1RD_0LE0LG_0LC0RF_1LD---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16927_13 : ~halts (TM_from_str "1RB1RE_0LC0RD_0LG0RD_1RE---_1LF0RF_0RB0LF_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16927_14 : ~halts (TM_from_str "1RB1RE_0LC0RD_1LA0RC_1RE---_1LF0RF_0RB0LG_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
