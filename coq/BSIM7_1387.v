(* BSIM7_1387.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1387) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36607829025 ops=23227616 p=12 *)
Lemma bsim_1387_00 : halts (TM_from_str "1RB1RE_0RC---_1RD1LG_0RE1LA_1LF0RC_0LA0LD_0LC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227632). vm_cast_no_check (eq_refl (Some true)). Qed.
