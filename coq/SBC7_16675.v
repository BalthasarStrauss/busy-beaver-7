(* SBC7_16675.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16675) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_16675_00 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LE_1LC0RA_1LG1LF_1LC---_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16675_01 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LE_1LC0RA_1RD0LF_1LE0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16675_02 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LE_1LE0RA_0RF0LE_0LD1LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16675_03 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LF_0LE0RA_0RC1RF_1LC0LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16675_04 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LF_1LE0RA_1RD0LF_1LC0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16675_05 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LF_1LE0RA_1RD0LF_1LC0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16675_06 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0RF_1LE0RA_1LC0LE_0RA0LC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16675_07 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0RF_1LE0RA_1RD0LF_1LE0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16675_08 : ~halts (TM_from_str "1RB1RC_0LA1LB_0RD0LE_1LE1RC_0LF0RA_1LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RB_0LD0RE_1RE1LC_0RF0LA_1RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16675_09 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_0LE0RF_1RF1LA_0RG---_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16675_10 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_1LA1RE_0RF1LA_0LA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16675_11 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_1LE0RB_0LF---_0RB1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_0LD0RE_1RE0LB_0RF---_0LB1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16675_12 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_1LE0RB_0LF---_0RB1LG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_0LD0RE_1RE0LB_0RF---_0LB1RG_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16675_13 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_1LE0RB_0LF---_1RB1LG_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_0LD0RE_1RE0LB_0RF---_1LB1RG_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16675_14 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0RG_1LE1RA_0LF---_0RB0LC_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
