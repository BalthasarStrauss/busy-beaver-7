(* BSIM7_12652.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12652) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6266176818102 ops=25034048 p=6 *)
Lemma bsim_12652_00 : halts (TM_from_str "1RB0RE_0RC0RG_1RD1LG_1LE0LD_1RA0RF_0LD1LF_0RD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25034064). vm_cast_no_check (eq_refl (Some true)). Qed.
