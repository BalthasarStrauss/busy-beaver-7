(* BSIM7_12516.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12516) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38310879709354 ops=30826970 p=12 *)
Lemma bsim_12516_00 : halts (TM_from_str "1RB1LE_0RC0RB_1RD1RB_0LA1LD_1LD0LF_0LG---_1LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30826986). vm_cast_no_check (eq_refl (Some true)). Qed.
