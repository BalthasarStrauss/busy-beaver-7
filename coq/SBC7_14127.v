(* SBC7_14127.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14127) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14127_00 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LA0RD_1RE0LC_1LA1RG_1LD---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LG_0RA0LD_1LE0RC_1RA1LG_1RD---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14127_01 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LA0RD_1RE1RG_1LA0RG_1LD---_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LG_0RA0LD_1LE1LG_1RA0LG_1RD---_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_14127_02 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LA1LD_0RE1RD_1LC1RA_0RE0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14127_03 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LA1RD_0RE---_1LC1RA_0RE0LG_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14127_04 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LA1RD_0RE---_1LC1RA_0RE0LG_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14127_05 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LA1RD_0RE0RC_1LC1RA_0RE0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14127_06 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LA1RD_0RE1RD_1LC1RA_0RE0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14127_07 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LA1RD_0RE1RF_1LC1RA_0RE0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14127_08 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LA1RD_0RE1RG_1LC1RA_0RE0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14127_09 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LA1RD_1LC0RE_0LF1RA_0RD1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14127_10 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LA1RD_1LC0RE_0LF1RA_0RD1LC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14127_11 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LA1RD_1LC0RE_1LC1RA_0RD1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14127_12 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LA1RD_1LC0RE_1LC1RA_0RE1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14127_13 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LA1RD_1RE0RE_1LC0RF_1LG0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;0;1] [0] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14127_14 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LF1RD_0RE1LD_1LC1RA_1RB1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
