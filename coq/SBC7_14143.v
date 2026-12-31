(* SBC7_14143.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14143) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14143_00 : ~halts (TM_from_str "1RB0LF_0LC1RF_---0LD_1LE0RA_1LA0LB_1LC0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LF_---0RD_1RE0LA_1RA0RB_1RC0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14143_01 : ~halts (TM_from_str "1RB0LF_0LC1RF_0LA0RD_1RE0LC_1LA1RG_1LD---_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LF_0RA0LD_1LE0RC_1RA1LG_1RD---_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14143_02 : ~halts (TM_from_str "1RB0LF_0LC1RF_0LA1RD_0RE0RA_1LC1RA_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14143_03 : ~halts (TM_from_str "1RB0LF_0LC1RF_0LA1RD_1RE---_1LA0RF_0RC0LG_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14143_04 : ~halts (TM_from_str "1RB0LF_0LC1RF_0RA1LD_0LE0LF_1LB---_0RG0RE_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14143_05 : ~halts (TM_from_str "1RB0LF_0LC1RF_0RA1LD_0LE0RB_1LB---_0RG0RE_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14143_06 : ~halts (TM_from_str "1RB0LF_0LC1RF_0RA1LD_0LE1LC_1LB---_0RG0RE_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14143_07 : ~halts (TM_from_str "1RB0LF_0LC1RF_0RA1LD_0LE1LC_1LB---_0RG0RE_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14143_08 : ~halts (TM_from_str "1RB0LF_0LC1RF_0RA1LD_0LE1LC_1LB---_0RG0RE_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14143_09 : ~halts (TM_from_str "1RB0LF_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RE_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14143_10 : ~halts (TM_from_str "1RB0LF_0LC1RF_1LD0RD_0RE1LD_1LB1RA_0RE1LG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_14143_11 : ~halts (TM_from_str "1RB0LF_0LC1RF_1LE1LD_0LE---_1LA1LG_0RB0RA_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LF_1RE1RD_0RE---_1RA1RG_0LB0LA_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [1;0] [0] [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14143_12 : ~halts (TM_from_str "1RB0LF_0LC1RF_1RA1LD_0LE0RB_1LB1LC_0RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14143_13 : ~halts (TM_from_str "1RB0LF_0LC1RF_1RE0LD_0RB1RC_1LA---_1RG0LC_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14143_14 : ~halts (TM_from_str "1RB0LF_0LC1RF_1RE0RD_0LB0RG_1LA---_1RG1RB_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
