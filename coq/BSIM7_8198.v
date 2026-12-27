(* BSIM7_8198.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8198) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=146290696137766 ops=38342624 p=12 *)
Lemma bsim_8198_00 : halts (TM_from_str "1RB---_1RC1LG_0RD0RE_1LE1RA_0LF0LE_1RG1LE_1RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38342640). vm_cast_no_check (eq_refl (Some true)). Qed.
