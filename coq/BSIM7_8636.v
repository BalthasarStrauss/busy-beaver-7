(* BSIM7_8636.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8636) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39861070679114 ops=35834405 p=12 *)
Lemma bsim_8636_00 : halts (TM_from_str "1RB0LA_0LC0RD_0RE1LA_0RC0RD_1LE0LF_1LG---_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35834421). vm_cast_no_check (eq_refl (Some true)). Qed.
